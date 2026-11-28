-- | Verification-condition generation: checking-mode traversal of each
-- | spec'd declaration (see docs/PLAN.md, "Semantics"). Sound but
-- | deliberately imprecise: anything outside the embeddable fragment is a
-- | per-function error, never a silent pass (ADR-006).
-- |
-- | Phase 1: calls to spec'd functions emit precondition obligations at the
-- | call site and bind a fresh result variable carrying the instantiated
-- | result refinement; recursive calls assume the function's own spec.
-- | `assume` specs do the same for imported/FFI functions, on trust. Call
-- | facts are scoped to the path that made the call.
-- |
-- | Phase 2: user data types are opaque SMT sorts characterized by
-- | measures. A constructor binder contributes an is<Ctor> discriminator
-- | plus each measure's equation for that constructor as path facts; a
-- | constructor application binds a fresh value with the same facts.
-- | Measure result refinements (e.g. `len xs >= 0`) are instantiated at
-- | every application occurring in an obligation — the standard move that
-- | keeps the logic quantifier-free.
-- |
-- | Records (stage C): every record is a value of one opaque sort, and a
-- | field is an uninterpreted selector keyed by label and sort. A record's
-- | static sort lists only the fields its spec names (a view), so fields
-- | outside the view are never embedded and nothing is known about them. A
-- | literal binds a fresh record with one selector fact per field; an update
-- | binds a fresh record whose named fields take the new values, every one
-- | evaluated against the old record, and whose other viewed fields are
-- | carried over. A constructor field's refinement is an invariant: an
-- | obligation where the constructor is applied, a fact where it is matched.
module Lps.Vc
  ( Obligation
  , FnResult
  , checkModule
  , discName
  ) where

import Prelude

import Control.Monad.State.Trans (StateT, evalStateT, get, modify_, put)
import Control.Monad.Trans.Class (lift)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldM)
import Data.Map (Map)
import Data.Map as Map
import Control.Alternative (guard)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String as String
import Data.Traversable (for, for_, traverse)
import Data.Tuple (Tuple(..))
import Lps.CoreFn.Types (Alt, AltResult(..), Bind(..), Binder(..), Expr(..), Literal(..), Module, Qualified, Span, spanOf)
import Lps.Logic (Op(..), Sort(..), Term(..), apps, selName, subst, substAll, sortOf, tTrue)
import Lps.Resolve (FloatMap, Prim(..), PrimTable, buildFloats, buildTable, resolveGlobal)
import Lps.Spec.Syntax (DataDef, FnSpec, MeasureDef, RType, SpecFile, baseSort)

type Env = Map String Sort

type Ctx = { env :: Env, assumps :: Array Term }

type Obligation =
  { fnName :: String
  , span :: Span
  , decls :: Array (Tuple String Sort)
  , assumps :: Array Term
  , goal :: Term
  }

type FnResult = { fnName :: String, result :: Either String (Array Obligation) }

type CtorInfo = { dataName :: String, fields :: Array RType, siblings :: Array String }

type St =
  { table :: PrimTable
  , floats :: FloatMap
  , modName :: String
  , spec :: SpecFile
  , ctors :: Map String CtorInfo
  , measuresByData :: Map String (Array MeasureDef)
  , funSorts :: Map String Sort
  }

mkSt :: Module -> SpecFile -> St
mkSt mod spec =
  { table: buildTable mod
  , floats: buildFloats mod
  , modName: mod.name
  , spec
  , ctors
  , measuresByData
  , funSorts
  }
  where
  ctors = Map.fromFoldable do
    Tuple dataName d <- Map.toUnfoldable spec.datas :: Array (Tuple String DataDef)
    c <- d.ctors
    pure $ Tuple c.name
      { dataName
      , fields: c.fields
      , siblings: Array.filter (_ /= c.name) (map _.name d.ctors)
      }

  measuresByData = Array.foldl
    (\acc (Tuple _ m) -> Map.insertWith (<>) m.dataName [ m ] acc)
    Map.empty
    (Map.toUnfoldable spec.measures :: Array (Tuple String MeasureDef))

  funSorts = Map.fromFoldable $
    map (\(Tuple name m) -> Tuple name (baseSort m.result.base))
      (Map.toUnfoldable spec.measures :: Array (Tuple String MeasureDef))
      <> map (\(Tuple name _) -> Tuple (discName name) SBool)
        (Map.toUnfoldable ctors :: Array (Tuple String CtorInfo))

-- | Every constructor (or other qualified name) an expression applies.
ctorRefs :: Expr -> Array String
ctorRefs = case _ of
  EVar _ q -> case q.modName of
    Just _ -> [ q.ident ]
    Nothing -> []
  ELit _ (LArray es) -> Array.concatMap ctorRefs es
  ELit _ (LObject fs) -> Array.concatMap (ctorRefs <<< _.expr) fs
  ELit _ _ -> []
  EAbs _ _ b -> ctorRefs b
  EApp _ f a -> ctorRefs f <> ctorRefs a
  ECase _ scruts alts -> Array.concatMap ctorRefs scruts <> Array.concatMap altRefs alts
  ELet _ binds body -> Array.concatMap bindRefs binds <> ctorRefs body
  EAccessor _ _ e -> ctorRefs e
  EUpdate _ e us -> ctorRefs e <> Array.concatMap (ctorRefs <<< _.expr) us
  EOther _ _ -> []
  where
  altRefs alt = case alt.result of
    Unconditional e -> ctorRefs e
    Guarded gs -> Array.concatMap (\g -> ctorRefs g.guard <> ctorRefs g.expr) gs
  bindRefs = case _ of
    NonRec _ e -> ctorRefs e
    Rec bs -> Array.concatMap (ctorRefs <<< _.expr) bs

discName :: String -> String
discName ctor = "is" <> ctor

-- | Generator state. `fresh` only ever grows; `vars`/`facts`/`obls` are
-- | the call facts of the current scope (see `scoped`).
type GenSt =
  { fresh :: Int
  , vars :: Array (Tuple String Sort)
  , facts :: Array Term
  , obls :: Array Obligation
  }

type M a = StateT GenSt (Either String) a

throw :: forall a. String -> M a
throw = lift <<< Left

freshName :: String -> M String
freshName base = do
  s <- get
  put s { fresh = s.fresh + 1 }
  pure ("$" <> base <> show s.fresh)

-- | Run a computation collecting its call facts separately, restoring the
-- | enclosing scope's facts afterwards (the fresh counter carries through).
scoped
  :: forall a
   . M a
  -> M { value :: a, vars :: Array (Tuple String Sort), facts :: Array Term, obls :: Array Obligation }
scoped m = do
  saved <- get
  put saved { vars = [], facts = [], obls = [] }
  value <- m
  st <- get
  put st { vars = saved.vars, facts = saved.facts, obls = saved.obls }
  pure { value, vars: st.vars, facts: st.facts, obls: st.obls }

-- | Extend a context with the call facts of a scoped run.
extend :: Ctx -> Array (Tuple String Sort) -> Array Term -> Ctx
extend ctx vars facts =
  { env: Map.union ctx.env (Map.fromFoldable vars)
  , assumps: ctx.assumps <> facts
  }

checkModule :: Module -> SpecFile -> Array FnResult
checkModule mod spec = checked <> unchecked
  where
  checked = Map.toUnfoldable spec.fns <#> \(Tuple fnName fnSpec) ->
    { fnName
    , result: case Map.lookup fnName declMap of
        Nothing -> Left "no declaration with this name in the module"
        Just expr -> evalStateT
          (checkFn st fnName fnSpec expr)
          { fresh: 0, vars: [], facts: [], obls: [] }
    }

  -- A function without a spec is not verified. That is harmless unless it
  -- builds a value whose constructor fields carry refinements: every match
  -- on such a value assumes the invariant, so a builder nobody checked is a
  -- hole. Those are reported, never passed over in silence.
  unchecked = do
    Tuple name expr <- Map.toUnfoldable declMap
    guard (not (Map.member name spec.fns) && not (Map.member name spec.assumes))
    let refined = Array.nub (Array.filter hasInvariant (ctorRefs expr))
    guard (not (Array.null refined))
    pure
      { fnName: name
      , result: Left
          ( "NOT VERIFIED: no spec, but it builds " <> String.joinWith ", " refined
              <> ", whose constructor fields carry refinements; add a spec so the invariant is checked here"
          )
      }

  hasInvariant ctorName = case Map.lookup ctorName st.ctors of
    Just info -> Array.any (\rt -> rt.pred /= tTrue) info.fields
    Nothing -> false

  st = mkSt mod spec

  declMap :: Map String Expr
  declMap = Map.fromFoldable (Array.concatMap flat mod.decls)
    where
    flat = case _ of
      NonRec name expr -> [ Tuple name expr ]
      Rec binds -> map (\b -> Tuple b.name b.expr) binds

checkFn :: St -> String -> FnSpec -> Expr -> M (Array Obligation)
checkFn st fnName fnSpec = peel [] emptyCtx fnSpec.args
  where
  emptyCtx = { env: Map.empty, assumps: [] }

  peel :: Array (Tuple String String) -> Ctx -> Array RType -> Expr -> M (Array Obligation)
  peel sub ctx argSpecs expr = case Array.uncons argSpecs of
    Nothing -> do
      -- the result binder is renamed with the rest, to a name no code can
      -- have: a parameter named like it (purs names `_` as `v`) would
      -- otherwise capture it
      let
        res = fnSpec.result
          { binder = resultName
          , pred = applySub (Array.snoc sub (Tuple fnSpec.result.binder resultName)) fnSpec.result.pred
          }
      checkBody st fnName ctx res expr
    Just { head: a, tail } -> case expr of
      EAbs _ x body ->
        let
          sub' = if a.binder == "_" then sub else Array.snoc sub (Tuple a.binder x)
          assumption = applySub sub' a.pred
          ctx' =
            { env: Map.insert x (baseSort a.base) ctx.env
            , assumps: pushNonTrivial assumption ctx.assumps
            }
        in
          peel sub' ctx' tail body
      _ -> throw "body has fewer lambdas than the spec has arguments"

-- | Spec binders to code names, simultaneously (see `substAll`).
applySub :: Array (Tuple String String) -> Term -> Term
applySub sub = substAll (map (\(Tuple b n) -> Tuple b (TVar n)) sub)

-- | The checked function's result, under a name `$` keeps out of code.
resultName :: String
resultName = "$lps$result"

pushNonTrivial :: Term -> Array Term -> Array Term
pushNonTrivial t ts = if t == tTrue then ts else Array.snoc ts t

checkBody :: St -> String -> Ctx -> RType -> Expr -> M (Array Obligation)
checkBody st fnName ctx res = case _ of
  ECase _ scruts alts -> do
    r <- scoped (traverse (embed st fnName ctx) scruts)
    let
      ctx0' = extend ctx r.vars r.facts
      -- scrutinizing a measured data value: some declared constructor holds
      exhaustive = Array.mapMaybe (exhaustFact st ctx0'.env) r.value
      ctx0 = ctx0' { assumps = ctx0'.assumps <> exhaustive }
    obls <- checkAlts st fnName ctx0 res r.value alts
    pure (r.obls <> obls)
  ELet _ binds body -> do
    r <- scoped (foldM (bindLet st fnName) ctx binds)
    obls <- checkBody st fnName (extend r.value r.vars r.facts) res body
    pure (r.obls <> obls)
  EAbs _ _ _ -> throw "lambda beyond the spec's arity (HOF unsupported)"
  e -> do
    r <- scoped (embed st fnName ctx e)
    let
      ctx' = extend ctx r.vars r.facts
      goal = subst res.binder r.value res.pred
    pure (r.obls <> [ mkObligation st fnName (spanOf e) ctx' goal ])

exhaustFact :: St -> Env -> Term -> Maybe Term
exhaustFact st env t = case sortOf st.funSorts env t of
  Just (SData d) -> do
    dataDef <- Map.lookup d st.spec.datas
    { head, tail } <- Array.uncons (map (\c -> TApp (discName c.name) [ t ]) dataDef.ctors)
    pure (Array.foldl (TBin Or) head tail)
  _ -> Nothing

-- | Instantiate measure result refinements for every measure application
-- | occurring in the obligation (assumptions and goal alike).
mkObligation :: St -> String -> Span -> Ctx -> Term -> Obligation
mkObligation st fnName span ctx goal =
  { fnName
  , span
  , decls: Map.toUnfoldable ctx.env
  , assumps: ctx.assumps <> instanceFacts
  , goal
  }
  where
  instanceFacts = Array.nubEq do
    a <- Array.concatMap apps (Array.snoc ctx.assumps goal)
    case Map.lookup a.fn st.spec.measures of
      Just m | m.result.pred /= tTrue ->
        [ subst m.result.binder (TApp a.fn a.args) m.result.pred ]
      _ -> []

bindLet :: St -> String -> Ctx -> Bind -> M Ctx
bindLet st fnName ctx = case _ of
  NonRec x e -> do
    scope0 <- get
    -- rebinding a name already in scope would mix two values' facts
    when (Map.member x ctx.env || Array.any (\(Tuple n _) -> n == x) scope0.vars)
      (throw ("let rebinds " <> x <> ", a name already in scope"))
    t <- embed st fnName ctx e
    scope <- get
    let envNow = Map.union ctx.env (Map.fromFoldable scope.vars)
    sort <- case sortOf st.funSorts envNow t of
      Just s -> pure s
      Nothing -> throw ("cannot infer sort of let-bound " <> x)
    pure
      { env: Map.insert x sort ctx.env
      , assumps: Array.snoc ctx.assumps (TBin Eq (TVar x) t)
      }
  Rec _ -> throw "recursive let is unsupported"

-- | One alternative's binder row against the scrutinee terms.
type BinderRow =
  { conds :: Array Term -- refutable conditions (negated for later alts)
  , facts :: Array Term -- assumed but never negated (measure equations)
  , binds :: Array { name :: String, term :: Term } -- var binders
  , newVars :: Array (Tuple String Sort) -- constructor field binders
  }

emptyRow :: BinderRow
emptyRow = { conds: [], facts: [], binds: [], newVars: [] }

binderRow :: St -> Ctx -> Array Term -> Array Binder -> M BinderRow
binderRow st ctx scruts binders =
  if Array.length binders /= Array.length scruts then
    throw "binder/scrutinee arity mismatch"
  else
    foldM step emptyRow (Array.zip binders scruts)
  where
  step acc (Tuple b scrutT) = case b of
    BLit (LInt k) -> pure acc { conds = Array.snoc acc.conds (TBin Eq scrutT (TInt k)) }
    BLit (LBool v) -> pure acc { conds = Array.snoc acc.conds (TBin Eq scrutT (TBool v)) }
    BLit (LArray _) -> throw "array patterns are unsupported (match on length instead)"
    BLit (LObject _) -> throw "unexpected record literal in a binder"
    BRecord fields -> case sortOf st.funSorts ctx.env scrutT of
      Just (SRecord row) -> foldM (\a f -> recordField row a { label: f.label, binder: f.binder, scrut: scrutT }) acc fields
      _ -> throw "record pattern on a value whose spec does not give it a record type"
    BLit (LOther tag) -> throw ("unsupported literal binder: " <> tag)
    BVar x -> case sortOf st.funSorts ctx.env scrutT of
      Just _ -> pure acc { binds = Array.snoc acc.binds { name: x, term: scrutT } }
      Nothing -> throw "cannot infer scrutinee sort for var binder"
    BNull -> pure acc
    BCtor ctorName subs -> do
      info <- case Map.lookup ctorName st.ctors of
        Just i -> pure i
        Nothing -> throw
          ( "constructor " <> ctorName
              <> " is not declared in the spec file (add a data declaration)"
          )
      when (Array.length subs /= Array.length info.fields)
        (throw ("constructor " <> ctorName <> " arity mismatch"))
      -- each field gets a variable: the binder's own name, or fresh
      fieldVars <- for (Array.zip subs info.fields) \(Tuple sub rt) ->
        case sub of
          BVar x -> pure (Tuple x (baseSort rt.base))
          BNull -> do
            n <- freshName "f"
            pure (Tuple n (baseSort rt.base))
          _ -> throw ("nested pattern in " <> ctorName <> " is unsupported (bind a variable and match again)")
      let
        fieldTerms = map (\(Tuple n _) -> TVar n) fieldVars
        measureFacts = ctorFacts st info.dataName ctorName scrutT fieldTerms
        -- the data type's invariant, given back by the match
        invariants = Array.mapMaybe
          (\(Tuple rt t) -> if rt.pred == tTrue then Nothing else Just (subst rt.binder t rt.pred))
          (Array.zip info.fields fieldTerms)
      pure acc
        { conds = Array.snoc acc.conds (TApp (discName ctorName) [ scrutT ])
        , facts = acc.facts <> measureFacts <> invariants
        , newVars = acc.newVars <> fieldVars
        }
    BOther tag -> throw ("unsupported binder: " <> tag)

  -- one field of a record pattern: its value is the selector on the scrutinee
  recordField row acc f = case Array.find (\(Tuple l _) -> l == f.label) row of
    Nothing -> throw ("record pattern reads field " <> f.label <> ", which is not in the spec's view of this record")
    Just (Tuple _ fieldSort) -> do
      let value = TApp (selName f.label fieldSort) [ f.scrut ]
      case f.binder of
        BVar x -> pure acc { binds = Array.snoc acc.binds { name: x, term: value } }
        BNull -> pure acc
        BLit (LInt k) -> pure acc { conds = Array.snoc acc.conds (TBin Eq value (TInt k)) }
        BLit (LBool v) -> pure acc { conds = Array.snoc acc.conds (TBin Eq value (TBool v)) }
        _ -> throw ("nested pattern in record field " <> f.label <> " is unsupported")

-- | The facts a constructor contributes about a value: its discriminator,
-- | its siblings' negated discriminators, and each measure's equation.
ctorFacts :: St -> String -> String -> Term -> Array Term -> Array Term
ctorFacts st dataName ctorName value fieldTerms =
  siblingFacts <> measureFacts
  where
  info = Map.lookup ctorName st.ctors
  siblingFacts = case info of
    Just i -> map (\s -> TNot (TApp (discName s) [ value ])) i.siblings
    Nothing -> []
  measureFacts = do
    m <- fromMaybe [] (Map.lookup dataName st.measuresByData)
    case Map.lookup ctorName m.eqns of
      Just eqn ->
        let
          rhs = substAll (Array.zip eqn.params fieldTerms) eqn.rhs
        in
          [ TBin Eq (TApp m.name [ value ]) rhs ]
      Nothing -> []

conjOf :: Array Term -> Term
conjOf ts = case Array.uncons ts of
  Nothing -> tTrue
  Just { head, tail } -> Array.foldl (TBin And) head tail

checkAlts :: St -> String -> Ctx -> RType -> Array Term -> Array Alt -> M (Array Obligation)
checkAlts st fnName ctx res scruts alts = do
  result <- foldM step { negs: [], obls: [] } alts
  pure result.obls
  where
  step acc alt = do
    row <- binderRow st ctx scruts alt.binders
    let
      bindEnv = Map.fromFoldable
        ( Array.mapMaybe
            (\b -> map (Tuple b.name) (sortOf st.funSorts ctx.env b.term))
            row.binds
        )
      bindEqs = map (\b -> TBin Eq (TVar b.name) b.term) row.binds
      ctxAlt =
        { env: Map.union ctx.env (Map.union bindEnv (Map.fromFoldable row.newVars))
        , assumps: ctx.assumps <> acc.negs <> row.conds <> row.facts <> bindEqs
        }
    obls <- checkResult ctxAlt alt.result
    let
      negs' =
        if Array.null row.conds then acc.negs -- irrefutable row: nothing to negate
        else Array.snoc acc.negs (TNot (conjOf row.conds))
    pure { negs: negs', obls: acc.obls <> obls }

  checkResult ctxAlt = case _ of
    Unconditional e -> checkBody st fnName ctxAlt res e
    Guarded gs -> do
      result <- foldM
        ( \acc g -> do
            r <- scoped (embed st fnName ctxAlt g.guard)
            let ctxG = extend ctxAlt r.vars r.facts
            obls <- checkBody st fnName
              (ctxG { assumps = ctxG.assumps <> acc.notPrev <> [ r.value ] })
              res
              g.expr
            pure
              { notPrev: Array.snoc acc.notPrev (TNot r.value)
              , obls: acc.obls <> r.obls <> obls
              }
        )
        { notPrev: [], obls: [] }
        gs
      pure result.obls

-- | Embed a CoreFn expression as a logic term, recording call facts and
-- | call-precondition obligations in the generator state.
embed :: St -> String -> Ctx -> Expr -> M Term
embed st fnName ctx = go
  where
  go = case _ of
    ELit _ (LInt n) -> pure (TInt n)
    ELit _ (LBool b) -> pure (TBool b)
    ELit _ (LArray elems) -> do
      -- element values are erased (only length is visible to the logic),
      -- but embedding each element still fires any call obligations inside
      _ <- traverse go elems
      n <- freshName "arr"
      modify_ \s -> s
        { vars = Array.snoc s.vars (Tuple n (SData "Array"))
        , facts = Array.snoc s.facts
            (TBin Eq (TApp "length" [ TVar n ]) (TInt (Array.length elems)))
        }
      pure (TVar n)
    ELit sp (LOther tag) -> cannot sp ("literal " <> tag)
    ELit sp (LObject fields) -> do
      ts <- traverse (\f -> go f.expr) fields
      sorts <- for (Array.zip fields ts) \(Tuple f t) -> do
        s <- sortHere sp t
        case s of
          SRecord _ -> cannot sp ("record nested in a record (field " <> f.label <> ")")
          _ -> pure (Tuple f.label s)
      mkRecord (Array.zipWith (\(Tuple l s) t -> { label: l, sort: s, value: t }) sorts ts)
    EAccessor sp label e -> do
      t <- go e
      s <- sortHere sp t
      case s of
        SRecord row -> case Array.find (\(Tuple l _) -> l == label) row of
          Just (Tuple _ fieldSort) -> pure (TApp (selName label fieldSort) [ t ])
          Nothing -> cannot sp ("read of field " <> label <> ", which is not in the spec's view of this record (add it to the spec)")
        _ -> cannot sp ("field access ." <> label <> " on a value whose spec does not give it a record type")
    EUpdate sp e updates -> do
      old <- go e
      s <- sortHere sp old
      row <- case s of
        SRecord r -> pure r
        _ -> cannot sp "record update on a value whose spec does not give it a record type"
      -- every new value is embedded before the new record exists, so each
      -- reads the old record: no alias capture
      news <- for updates \u -> do
        t <- go u.expr
        us <- sortHere sp t
        case us of
          SRecord _ -> cannot sp ("record nested in a record (field " <> u.label <> ")")
          _ -> pure { label: u.label, sort: us, value: t }
      let
        updated = map _.label news
        carried = Array.mapMaybe
          ( \(Tuple l fs) ->
              if Array.elem l updated then Nothing
              else Just { label: l, sort: fs, value: TApp (selName l fs) [ old ] }
          )
          row
      mkRecord (carried <> news)
    -- a let inside an expression (purs binds a record before updating it
    -- inside a constructor argument): each binding becomes a scope variable
    -- with its defining equation, so the facts outlive the expression
    ELet sp binds body -> do
      for_ binds \b -> case b of
        NonRec x e -> do
          scope0 <- get
          when (Map.member x ctx.env || Array.any (\(Tuple n _) -> n == x) scope0.vars)
            (cannot sp ("let rebinding " <> x <> ", a name already in scope"))
          t <- go e
          s <- sortHere sp t
          modify_ \st' -> st'
            { vars = Array.snoc st'.vars (Tuple x s)
            , facts = Array.snoc st'.facts (TBin Eq (TVar x) t)
            }
        Rec _ -> cannot sp "recursive let"
      scope1 <- get
      embed st fnName (extend ctx scope1.vars []) body
    EVar sp q -> embedVar sp q
    e@(EApp _ _ _) -> embedApp e
    e -> cannot (spanOf e) (exprTag e)

  cannot :: forall a. Span -> String -> M a
  cannot sp what = throw
    ("cannot embed " <> what <> loc <> " (outside the supported fragment)")
    where
    loc = if sp.startLine == 0 then "" else " at line " <> show sp.startLine

  embedVar sp q = case q.modName of
    Nothing ->
      if Map.member q.ident ctx.env then pure (TVar q.ident)
      else cannot sp ("unbound variable " <> q.ident)
    Just "Data.Boolean" | q.ident == "otherwise" -> pure (TBool true)
    Just _ -> case Map.lookup q.ident st.ctors of
      Just info | Array.null info.fields -> mkCtorTerm sp q.ident info []
      _ -> cannot sp ("reference to " <> qualShow q)

  embedApp e = do
    let spine = flatten e []
    case spine.head of
      EVar sp q -> case localPrim q of
        Just prim -> applyPrim sp prim spine.args
        Nothing -> case Array.uncons spine.args of
          Just { head: EVar _ dict, tail }
            | Just prim <- resolveGlobal q dict -> applyPrim sp prim tail
          _ -> case Map.lookup q.ident st.ctors of
            Just info -> do
              when (Array.length spine.args /= Array.length info.fields)
                (cannot sp ("partial application of constructor " <> q.ident))
              ts <- traverse go spine.args
              mkCtorTerm sp q.ident info ts
            Nothing -> case callSpec q of
              Just spec -> emitCall (spanOf e) q spec spine.args
              Nothing -> cannot sp ("call to " <> qualShow q)
      other -> cannot (spanOf other) "higher-order application"

  -- the sort of a term embedded in this scope
  sortHere sp t = do
    scope <- get
    case sortOf st.funSorts (Map.union ctx.env (Map.fromFoldable scope.vars)) t of
      Just s -> pure s
      Nothing -> cannot sp "a value of unknown sort"

  -- a fresh record with one selector fact per field
  mkRecord fields = do
    n <- freshName "rec"
    let
      row = Array.sortWith (\(Tuple l _) -> l) (map (\f -> Tuple f.label f.sort) fields)
      facts = map (\f -> TBin Eq (TApp (selName f.label f.sort) [ TVar n ]) f.value) fields
    modify_ \s -> s
      { vars = Array.snoc s.vars (Tuple n (SRecord row))
      , facts = s.facts <> facts
      }
    pure (TVar n)

  -- a constructor application: a fresh value plus everything the
  -- constructor implies about it, after proving the data type's invariant
  -- for the fields it is given
  mkCtorTerm ctorSpan ctorName info argTerms = do
    scope0 <- get
    let ctxHere = extend ctx scope0.vars scope0.facts
    for_ (Array.zip info.fields argTerms) \(Tuple rt t) ->
      when (rt.pred /= tTrue) do
        let goal = subst rt.binder t rt.pred
        modify_ \s -> s { obls = Array.snoc s.obls (mkObligation st fnName ctorSpan ctxHere goal) }
    n <- freshName ctorName
    let
      value = TVar n
      facts =
        [ TApp (discName ctorName) [ value ] ]
          <> ctorFacts st info.dataName ctorName value argTerms
    modify_ \s -> s
      { vars = Array.snoc s.vars (Tuple n (SData info.dataName))
      , facts = s.facts <> facts
      }
    pure value

  localPrim q = case q.modName of
    Just m | m == st.modName -> Map.lookup q.ident st.table
    _ -> Nothing

  applyPrim sp prim args = do
    ts <- traverse go args
    case prim, ts of
      Prim2 op, [ l, r ] -> pure (TBin op l r)
      PrimNeg, [ t ] -> pure (TNeg t)
      PrimNot, [ t ] -> pure (TNot t)
      _, _ -> cannot sp "partially applied primitive"

  callSpec :: Qualified -> Maybe FnSpec
  callSpec q = case q.modName of
    Just m | m == st.modName ->
      case Map.lookup q.ident st.spec.fns of
        Just s -> Just s
        Nothing -> Map.lookup q.ident st.floats >>= \method ->
          Map.lookup method.ident st.spec.assumes
    Just _ -> Map.lookup q.ident st.spec.assumes
    Nothing -> Nothing

  emitCall :: Span -> Qualified -> FnSpec -> Array Expr -> M Term
  emitCall sp q spec args = do
    when (Array.length args /= Array.length spec.args)
      ( cannot sp
          ( "call to " <> qualShow q <> " with " <> show (Array.length args)
              <> " args against a " <> show (Array.length spec.args)
              <> "-arg spec (partial application unsupported)"
          )
      )
    ts <- traverse go args
    let
      pairs = Array.zip spec.args ts
      -- all of the callee's binders at once, so a caller's variable named
      -- like one of them cannot be captured
      bindings = Array.mapMaybe
        (\(Tuple a t) -> if a.binder == "_" then Nothing else Just (Tuple a.binder t))
        pairs
      instantiate = substAll bindings
    scope <- get
    let ctxHere = extend ctx scope.vars scope.facts
    for_ pairs \(Tuple a t) -> do
      let goal = instantiate a.pred
      when (goal /= tTrue)
        (modify_ \s -> s { obls = Array.snoc s.obls (mkObligation st fnName sp ctxHere goal) })
    n <- freshName q.ident
    let
      resSort = baseSort spec.result.base
      fact = substAll (Array.snoc bindings (Tuple spec.result.binder (TVar n))) spec.result.pred
    modify_ \s -> s
      { vars = Array.snoc s.vars (Tuple n resSort)
      , facts = if fact == tTrue then s.facts else Array.snoc s.facts fact
      }
    pure (TVar n)

  flatten expr args = case expr of
    EApp _ f a -> flatten f (Array.cons a args)
    head -> { head, args }

exprTag :: Expr -> String
exprTag = case _ of
  EVar _ _ -> "variable"
  ELit _ _ -> "literal"
  EAbs _ _ _ -> "lambda"
  EAccessor _ _ _ -> "field access"
  EUpdate _ _ _ -> "record update"
  EApp _ _ _ -> "application"
  ECase _ _ _ -> "case"
  ELet _ _ _ -> "let"
  EOther _ tag -> tag

qualShow :: Qualified -> String
qualShow q = case q.modName of
  Just m -> m <> "." <> q.ident
  Nothing -> q.ident
