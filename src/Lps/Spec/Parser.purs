-- | Parser for `.lps` spec files (ADR-003: specs live beside sources, the
-- | .purs file is untouched). Rejects non-linear arithmetic at parse time
-- | so every obligation stays decidable (ADR-005).
-- |
-- | Phase 2 declarations:
-- |
-- |   data IntList = INil | ICons Int IntList
-- |   measure len :: IntList -> { v : Int | v >= 0 }
-- |     INil = 0
-- |     ICons x xs = 1 + len xs
-- |
-- | Records (stage C): a record type is a base, and its fields may carry
-- | refinements, which become one predicate over `binder.label`:
-- |
-- |   type Zone = { id :: Int, target_temp :: { v : Int | 50 <= v && v <= 300 } }
-- |   lowOf :: { z : Zone } -> { v : Int | v == z.target_temp - 1 }
module Lps.Spec.Parser
  ( parseSpecFile
  ) where

import Prelude

import Control.Alt ((<|>))
import Control.Lazy (fix)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldM, traverse_)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits (fromCharArray)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Lps.Logic (Op(..), Term(..), conj, selName, subst, tTrue)
import Lps.Spec.Syntax (Base(..), FnSpec, RType, SpecFile, baseSort, trivial)
import Parsing (Parser, fail, runParser, parseErrorMessage)
import Parsing.Combinators (many, notFollowedBy, option, sepBy, sepBy1, try)
import Parsing.Expr (Assoc(..), Operator(..), buildExprParser)
import Parsing.String (char, eof, string)
import Parsing.String.Basic (alphaNum, intDecimal, letter, lower, skipSpaces, upper)

-- Surface declarations before name resolution
data RTypeRaw
  = RRef String
  | RRecord (Array { label :: String, ty :: RTypeRaw })
  | RRefined { binder :: String, base :: RTypeRaw, pred :: Term }

data Decl
  = DAlias String RTypeRaw
  | DFn String (Array RTypeRaw)
  | DAssume String (Array RTypeRaw)
  | DData String (Array { name :: String, fieldTys :: Array RTypeRaw })
  | DMeasure
      { name :: String
      , arg :: RTypeRaw
      , result :: RTypeRaw
      , eqns :: Array { ctor :: String, params :: Array String, rhs :: Term }
      }

type P a = Parser String a

lexeme :: forall a. P a -> P a
lexeme p = p <* skipSpaces

symbol :: String -> P String
symbol s = lexeme (try (string s))

keyword :: String -> P String
keyword s = lexeme (try (string s <* notFollowedBy alphaNum))

identChar :: P Char
identChar = alphaNum <|> char '_' <|> char '\''

-- | Reserved words may not be variable names — without this, the
-- | juxtaposition application parser (`len xs`) would swallow a following
-- | `type`/`data`/... keyword as another argument.
reserved :: Set String
reserved = Set.fromFoldable
  [ "type", "data", "measure", "assume", "not", "true", "false" ]

varId :: P String
varId = try $ lexeme do
  c <- lower <|> char '_'
  cs <- many identChar
  let name = fromCharArray ([ c ] <> Array.fromFoldable cs)
  when (Set.member name reserved) (fail (name <> " is reserved"))
  pure name

-- | A record label: any identifier, reserved words included (a column
-- | called `type` keeps its name). Quoted labels and apostrophes are refused
-- | because the label becomes part of an SMT symbol.
labelId :: P String
labelId = lexeme do
  _ <- option unit (char '"' *> fail "quoted record labels are not supported")
  c <- letter <|> char '_'
  cs <- many (alphaNum <|> char '_')
  _ <- option unit (char '\'' *> fail "record labels containing an apostrophe are not supported")
  pure (fromCharArray ([ c ] <> Array.fromFoldable cs))

-- | `.label` after an atom: field access, resolved to a selector later.
withFields :: P Term -> P Term
withFields p = do
  t <- p
  labels <- many (try (char '.' *> labelId))
  pure (Array.foldl (\acc l -> TSel l acc) t (Array.fromFoldable labels))

conId :: P String
conId = lexeme do
  c <- upper
  cs <- many identChar
  pure (fromCharArray ([ c ] <> Array.fromFoldable cs))

term :: P Term
term = fix \p ->
  let
    -- an atom that is not an application (application arguments)
    --
    -- A variable followed by `::` is not an argument: it is the name of the
    -- next declaration. The spec language has no layout, so without this
    -- check a measure equation ending in an application (`Accepted z =
    -- zoneValid z`) swallowed the function spec on the following line as one
    -- more argument, and the file failed with "Expected EOF". It only ever
    -- worked when the next declaration began with a reserved word.
    atomNoApp =
      (TInt <$> lexeme intDecimal)
        <|> (keyword "true" $> TBool true)
        <|> (keyword "false" $> TBool false)
        <|> withFields (TVar <$> try (varId <* notFollowedBy (symbol "::")))
        <|> withFields (symbol "(" *> p <* symbol ")")

    -- `len xs` juxtaposition: a variable followed by atoms is an
    -- uninterpreted (measure) application
    atom =
      (TInt <$> lexeme intDecimal)
        <|> (keyword "true" $> TBool true)
        <|> (keyword "false" $> TBool false)
        <|> withFields appOrVar
        <|> withFields (symbol "(" *> p <* symbol ")")

    appOrVar = do
      name <- varId
      args <- many atomNoApp
      pure case Array.fromFoldable args of
        [] -> TVar name
        as -> TApp name as

    infixOp s op assoc = Infix (symbol s $> TBin op) assoc

    table =
      [ [ Prefix (keyword "not" $> TNot) ]
      , [ infixOp "*" Mul AssocLeft ]
      , [ infixOp "+" Add AssocLeft, infixOp "-" Sub AssocLeft ]
      , [ infixOp "==" Eq AssocNone
        , infixOp "/=" Neq AssocNone
        , infixOp "<=" Le AssocNone
        , infixOp ">=" Ge AssocNone
        , infixOp "<" Lt AssocNone
        , infixOp ">" Gt AssocNone
        ]
      , [ infixOp "&&" And AssocRight ]
      , [ infixOp "||" Or AssocRight ]
      ]
  in
    buildExprParser table atom

-- | `Name`, `{ binder : base | pred }`, or `{ label :: type, ... }`.
rtypeRaw :: P RTypeRaw
rtypeRaw = fix \self ->
  let
    singleColon = lexeme (try (char ':' <* notFollowedBy (char ':')))

    refinedRest = do
      binder <- try (varId <* singleColon)
      base <- self
      pred <- option (TBool true) (symbol "|" *> term)
      _ <- symbol "}"
      pure (RRefined { binder, base, pred })

    recordRest = do
      fields <- Array.fromFoldable <$> sepBy fieldDecl (symbol ",")
      _ <- symbol "}"
      pure (RRecord fields)

    fieldDecl = do
      label <- labelId
      _ <- symbol "::"
      ty <- self
      pure { label, ty }
  in
    (symbol "{" *> (refinedRest <|> recordRest)) <|> (RRef <$> conId)

fnShape :: P (Array RTypeRaw)
fnShape = Array.fromFoldable <$> sepBy1 rtypeRaw (symbol "->")

decl :: P Decl
decl = alias <|> dataDecl <|> measureDecl <|> assumeSpec <|> fnSpec
  where
  alias = do
    _ <- keyword "type"
    name <- conId
    _ <- symbol "="
    DAlias name <$> rtypeRaw

  dataDecl = do
    _ <- keyword "data"
    name <- conId
    _ <- symbol "="
    ctors <- sepBy1 ctor (symbol "|")
    pure (DData name (Array.fromFoldable ctors))

  ctor = do
    name <- conId
    fieldTys <- Array.fromFoldable <$> many rtypeRaw
    pure { name, fieldTys }

  measureDecl = do
    _ <- keyword "measure"
    name <- varId
    _ <- symbol "::"
    shape <- fnShape
    { arg, result } <- case shape of
      [ arg, result ] -> pure { arg, result }
      _ -> fail "a measure has exactly one argument"
    eqns <- Array.fromFoldable <$> many eqn
    pure (DMeasure { name, arg, result, eqns })

  eqn = try do
    ctorName <- conId
    params <- Array.fromFoldable <$> many varId
    _ <- symbol "="
    rhs <- term
    pure { ctor: ctorName, params, rhs }

  assumeSpec = do
    _ <- keyword "assume"
    name <- varId
    _ <- symbol "::"
    DAssume name <$> fnShape

  fnSpec = do
    name <- varId
    _ <- symbol "::"
    DFn name <$> fnShape

specFile :: P (Array Decl)
specFile = skipSpaces *> (Array.fromFoldable <$> many decl) <* eof

-- | Line comments (`-- ...`) are stripped before parsing.
stripComments :: String -> String
stripComments input =
  String.joinWith "\n" (map stripLine (String.split (String.Pattern "\n") input))
  where
  stripLine line = case String.indexOf (String.Pattern "--") line of
    Just i -> String.take i line
    Nothing -> line

-- | Only linear arithmetic: at least one side of every `*` is a literal.
-- | Uninterpreted applications count as non-literal atoms.
checkLinear :: Term -> Either String Unit
checkLinear = case _ of
  TInt _ -> pure unit
  TBool _ -> pure unit
  TVar _ -> pure unit
  TBin Mul l r -> do
    case l, r of
      TInt _, _ -> pure unit
      _, TInt _ -> pure unit
      _, _ -> Left "non-linear multiplication in refinement (both operands are non-literals)"
    checkLinear l *> checkLinear r
  TBin _ l r -> checkLinear l *> checkLinear r
  TNeg t -> checkLinear t
  TNot t -> checkLinear t
  TApp _ args -> traverse_ checkLinear args
  TSel _ t -> checkLinear t

type Acc =
  { aliases :: Map String RType
  , fns :: Map String FnSpec
  , assumes :: Map String FnSpec
  , datas :: Map String { name :: String, ctors :: Array { name :: String, fields :: Array RType } }
  , measures :: Map String { name :: String, dataName :: String, result :: RType, eqns :: Map String { params :: Array String, rhs :: Term } }
  }

-- | `Array` is a built-in data sort with a built-in `length` measure and
-- | no spec-level constructors (arrays are built by literals and library
-- | functions, not pattern-matched constructors). Element types are
-- | erased: only length is visible to the logic.
builtinDatas :: Map String { name :: String, ctors :: Array { name :: String, fields :: Array RType } }
builtinDatas = Map.singleton "Array" { name: "Array", ctors: [] }

builtinMeasures :: Map String { name :: String, dataName :: String, result :: RType, eqns :: Map String { params :: Array String, rhs :: Term } }
builtinMeasures = Map.singleton "length"
  { name: "length"
  , dataName: "Array"
  , result: { binder: "v", base: BInt, pred: TBin Ge (TVar "v") (TInt 0) }
  , eqns: Map.empty
  }

resolve :: Array Decl -> Either String SpecFile
resolve decls = do
  result <- foldM step
    { aliases: Map.empty, fns: Map.empty, assumes: Map.empty, datas: builtinDatas, measures: builtinMeasures }
    decls
  pure
    { fns: result.fns
    , assumes: result.assumes
    , datas: result.datas
    , measures: result.measures
    }
  where
  -- data names are visible to every declaration, including forward ones
  dataNames :: Set String
  dataNames = Set.fromFoldable (Array.mapMaybe dataName decls)
    where
    dataName = case _ of
      DData name _ -> Just name
      _ -> Nothing

  baseName :: String -> Maybe Base
  baseName = case _ of
    "Int" -> Just BInt
    "Boolean" -> Just BBool
    "Array" -> Just (BData "Array")
    name | Set.member name dataNames -> Just (BData name)
    _ -> Nothing

  step :: Acc -> Decl -> Either String Acc
  step acc = case _ of
    DAlias name raw -> do
      rt <- resolveRaw acc Map.empty raw
      checkLinear rt.pred
      pure acc { aliases = Map.insert name rt acc.aliases }
    DFn name raws -> do
      fnSpec <- mkFnSpec acc name raws
      pure acc { fns = Map.insert name fnSpec acc.fns }
    DAssume name raws -> do
      fnSpec <- mkFnSpec acc name raws
      pure acc { assumes = Map.insert name fnSpec acc.assumes }
    DData name ctors -> do
      when (name == "Array" || name == "Int" || name == "Boolean" || name == "Record")
        (Left (name <> " is a built-in type and cannot be redeclared"))
      resolved <- traverse
        ( \c -> do
            fields <- traverse
              ( \raw -> case resolveRaw acc Map.empty raw of
                  Right rt -> do
                    checkLinear rt.pred
                    Right rt
                  Left msg -> Left (msg <> " (in constructor " <> c.name <> ")")
              )
              c.fieldTys
            pure { name: c.name, fields }
        )
        ctors
      pure acc { datas = Map.insert name { name, ctors: resolved } acc.datas }
    DMeasure m -> do
      argT <- resolveRaw acc Map.empty m.arg
      resultT <- resolveRaw acc Map.empty m.result
      checkLinear resultT.pred
      dataName <- case argT.base of
        BData d -> Right d
        _ -> Left ("measure " <> m.name <> " must take a declared data type")
      dataDef <- case Map.lookup dataName acc.datas of
        Just d -> Right d
        Nothing -> Left ("measure " <> m.name <> ": data " <> dataName <> " not declared yet")
      eqns <- foldM
        ( \eqAcc e -> do
            ctorDef <- case Array.find (\c -> c.name == e.ctor) dataDef.ctors of
              Just c -> Right c
              Nothing -> Left ("measure " <> m.name <> ": " <> e.ctor <> " is not a constructor of " <> dataName)
            when (Array.length e.params /= Array.length ctorDef.fields)
              ( Left
                  ( "measure " <> m.name <> ": " <> e.ctor <> " has "
                      <> show (Array.length ctorDef.fields)
                      <> " field(s), equation binds "
                      <> show (Array.length e.params)
                  )
              )
            rhs <- resolveSels (Map.fromFoldable (Array.zip e.params (map _.base ctorDef.fields))) e.rhs
            checkLinear rhs
            pure (Map.insert e.ctor { params: e.params, rhs } eqAcc)
        )
        Map.empty
        m.eqns
      when (Map.size eqns /= Array.length dataDef.ctors)
        (Left ("measure " <> m.name <> " must have exactly one equation per constructor of " <> dataName))
      pure acc
        { measures = Map.insert m.name
            { name: m.name, dataName, result: resultT, eqns }
            acc.measures
        }

  -- Earlier argument binders scope over later types, so field access in a
  -- later predicate can see an earlier record binder. A record type with
  -- field refinements and no binder of its own gets `$self<i>`, unique per
  -- position, so dependent substitution cannot confuse two of them.
  mkFnSpec acc name raws = do
    final <- foldM
      ( \st (Tuple i raw) -> do
          rt0 <- resolveRaw acc st.scope raw
          let
            rt =
              if rt0.binder == selfBinder then
                let b = selfBinder <> show i in rt0 { binder = b, pred = subst selfBinder (TVar b) rt0.pred }
              else rt0
          pure
            { scope: if rt.binder == "_" then st.scope else Map.insert rt.binder rt.base st.scope
            , tys: Array.snoc st.tys rt
            }
      )
      { scope: Map.empty, tys: [] }
      (Array.mapWithIndex Tuple raws)
    let tys = final.tys
    traverse_ (\rt -> checkLinear rt.pred) tys
    case Array.unsnoc tys of
      Nothing -> Left ("empty spec for " <> name)
      Just { init, last } -> pure { args: init, result: last }

  -- `scope` gives the bases of binders already in scope (earlier arguments),
  -- which field access in this type's predicate may mention.
  resolveRaw :: Acc -> Map String Base -> RTypeRaw -> Either String RType
  resolveRaw acc scope = case _ of
    RRef name -> case baseName name of
      Just b -> Right (trivial b)
      Nothing -> case Map.lookup name acc.aliases of
        Just rt -> Right rt
        Nothing -> Left ("unknown type " <> name)
    RRecord fields -> do
      resolved <- traverse
        ( \f -> do
            rt <- resolveRaw acc Map.empty f.ty
            case rt.base of
              BRecord _ -> Left ("field " <> f.label <> ": records nested in records are not supported")
              _ -> pure { label: f.label, rt }
        )
        fields
      let labels = map _.label resolved
      when (Array.length (Array.nub labels) /= Array.length labels)
        (Left ("duplicate label in record type: " <> String.joinWith ", " labels))
      let
        sorted = Array.sortWith _.label resolved
        base = BRecord (map (\f -> { label: f.label, base: f.rt.base }) sorted)
        preds = Array.mapMaybe
          ( \f ->
              if f.rt.pred == tTrue then Nothing
              else Just (subst f.rt.binder (TSel f.label (TVar selfBinder)) f.rt.pred)
          )
          sorted
      pred <- resolveSels (Map.insert selfBinder base scope) (conj preds)
      pure { binder: if Array.null preds then "_" else selfBinder, base, pred }
    RRefined r -> do
      rt0 <- resolveRaw acc scope r.base
      let
        inherited =
          if rt0.binder == "_" then [] else [ subst rt0.binder (TVar r.binder) rt0.pred ]
      pred <- resolveSels (Map.insert r.binder rt0.base scope) r.pred
      pure { binder: r.binder, base: rt0.base, pred: conj (inherited <> [ pred ]) }

-- | The binder a record type's field refinements are stated over when it
-- | has none of its own. `$` cannot be written in a spec, so it cannot
-- | capture a user's name.
selfBinder :: String
selfBinder = "$self"

-- | Resolve `x.label` to the selector for that label at that field's sort.
-- | `x` must be a binder in scope with a record base naming the label.
resolveSels :: Map String Base -> Term -> Either String Term
resolveSels scope = go
  where
  go = case _ of
    TSel l (TVar x) -> case Map.lookup x scope of
      Just (BRecord fs) -> case Array.find (\f -> f.label == l) fs of
        Just f -> Right (TApp (selName l (baseSort f.base)) [ TVar x ])
        Nothing -> Left ("field " <> l <> " is not in the record type of " <> x)
      Just _ -> Left (x <> "." <> l <> ": " <> x <> " is not a record")
      Nothing -> Left (x <> "." <> l <> ": " <> x <> " is not a binder in scope")
    TSel l _ -> Left ("field access ." <> l <> " is supported on binders only")
    TBin op l r -> TBin op <$> go l <*> go r
    TNeg t -> TNeg <$> go t
    TNot t -> TNot <$> go t
    TApp f args -> TApp f <$> traverse go args
    t -> Right t

parseSpecFile :: String -> Either String SpecFile
parseSpecFile input =
  case runParser (stripComments input) specFile of
    Left err -> Left ("spec parse error: " <> parseErrorMessage err)
    Right decls -> resolve decls
