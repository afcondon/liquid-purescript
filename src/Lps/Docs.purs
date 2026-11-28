-- | Signature cross-check against `docs.json` (externs are CBOR in purs
-- | 0.15.x; docs.json is the JSON source of truth for type signatures).
-- | Catches spec/code drift: a spec whose arity or base types disagree
-- | with the function's actual PureScript type fails before any solving.
-- |
-- | Records: a spec's record type is a view, so every field it names must
-- | exist in the declared record type at the same base; the declared type
-- | may have more fields, or an open tail. Type synonyms are expanded,
-- | including synonyms from other modules whose docs.json is supplied.
module Lps.Docs
  ( Declared
  , SigMap
  , Synonyms
  , readSigs
  , readSynonyms
  , referencedModules
  , crossCheck
  ) where

import Prelude

import Data.Argonaut.Core (Json, caseJsonObject, toArray, toString)
import Data.Array as Array
import Data.Either (Either(..), hush, note)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set as Set
import Data.String (joinWith)
import Data.String as String
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Foreign.Object (Object)
import Foreign.Object as Object
import Lps.Spec.Syntax (Base(..), FnSpec)

-- | A declared type, as far as the cross-check can read it. A record field
-- | of a type lps cannot embed (a String, a type variable) is `Nothing`.
data Declared
  = DInt
  | DBool
  | DData String
  | DRecord (Array { label :: String, base :: Maybe Declared })

-- | Function name -> argument types + result type, one per position, each
-- | Nothing where the position cannot be read (a type variable, an applied
-- | type). A constrained type maps to Nothing as a whole (its arity is not
-- | the spec's).
type SigMap = Map String (Maybe (Array (Maybe Declared)))

-- | Qualified synonym name (`Mod.Name`) -> its expansion, for synonyms
-- | without type arguments.
type Synonyms = Map String Json

asObject :: Json -> Either String (Object Json)
asObject = caseJsonObject (Left "expected object") Right

field :: Object Json -> String -> Either String Json
field o k = note ("missing field " <> k) (Object.lookup k o)

readSynonyms :: Json -> Synonyms
readSynonyms j = fromMaybe Map.empty $ hush do
  o <- asObject j
  modName <- field o "name" >>= (note "string" <<< toString)
  decls <- field o "declarations" >>= (note "expected array" <<< toArray)
  pure (Map.fromFoldable (Array.mapMaybe (syn modName) decls))
  where
  syn modName dj = hush do
    o <- asObject dj
    title <- field o "title" >>= (note "string" <<< toString)
    info <- field o "info" >>= asObject
    declType <- field info "declType" >>= (note "string" <<< toString)
    args <- field info "arguments" >>= (note "array" <<< toArray)
    if declType == "typeSynonym" && Array.null args then do
      ty <- field info "type"
      pure (Tuple (modName <> "." <> title) ty)
    else Left "not a plain synonym"

-- | Every module named by a type constructor anywhere in this JSON.
referencedModules :: Json -> Array String
referencedModules j = Array.fromFoldable (Set.fromFoldable (go j))
  where
  go x = case toArray x of
    Just xs -> Array.concatMap go xs
    Nothing -> case hush (asObject x) of
      Nothing -> []
      Just o ->
        let
          own = case Object.lookup "tag" o >>= toString, Object.lookup "contents" o >>= toArray of
            Just "TypeConstructor", Just [ ms, _ ] ->
              case toArray ms >>= traverse toString of
                Just mods | not (Array.null mods) -> [ joinWith "." mods ]
                _ -> []
            _, _ -> []
        in
          own <> Array.concatMap go (Array.fromFoldable (Object.values o))

readSigs :: Synonyms -> Json -> Either String SigMap
readSigs synonyms j = do
  o <- asObject j
  decls <- field o "declarations" >>= (note "expected array" <<< toArray)
  pure (Map.fromFoldable (Array.mapMaybe sig decls))
  where
  sig dj = hush do
    o <- asObject dj
    title <- field o "title" >>= (note "string" <<< toString)
    info <- field o "info" >>= asObject
    declType <- field info "declType" >>= (note "string" <<< toString)
    if declType == "value" then do
      ty <- field info "type"
      pure (Tuple title (flatten synonyms ty))
    else Left "not a value"

-- | Flatten `a -> b -> c` into [a, b, c], under any `forall`s. Nothing if
-- | some component cannot be read (a type variable, a constraint, an
-- | applied type constructor).
flatten :: Synonyms -> Json -> Maybe (Array (Maybe Declared))
flatten synonyms ty0 =
  if constrained body then Nothing else Just (go body)
  where
  body = stripForAll ty0

  go ty = case fnParts ty of
    Just { arg, rest } -> Array.cons (declared 0 arg) (go rest)
    Nothing -> [ declared 0 ty ]

  constrained t = fromMaybe false do
    o <- hush (asObject t)
    tag <- Object.lookup "tag" o >>= toString
    pure (tag == "ConstrainedType")

  stripForAll t = fromMaybe t do
    o <- hush (asObject t)
    tag <- Object.lookup "tag" o >>= toString
    guardJust (tag == "ForAll")
    c <- Object.lookup "contents" o >>= (hush <<< asObject)
    inner <- Object.lookup "type" c
    pure (stripForAll inner)

  fnParts t = do
    { con, args } <- typeApp t
    case args of
      [ arg, rest ] | constructorName con == Just "Prim.Function" -> Just { arg, rest }
      _ -> Nothing

  -- `TypeApp (TypeApp f a) b` as f applied to [a, b]
  typeApp t = do
    o <- hush (asObject t)
    tag <- Object.lookup "tag" o >>= toString
    guardJust (tag == "TypeApp")
    parts <- Object.lookup "contents" o >>= toArray
    case parts of
      [ f, a ] -> case typeApp f of
        Just inner -> Just { con: inner.con, args: Array.snoc inner.args a }
        Nothing -> Just { con: f, args: [ a ] }
      _ -> Nothing

  declared :: Int -> Json -> Maybe Declared
  declared depth t
    | depth > 20 = Nothing
    | otherwise = case constructorName t of
        Just "Prim.Int" -> Just DInt
        Just "Prim.Boolean" -> Just DBool
        Just qualified -> case Map.lookup qualified synonyms of
          Just expansion -> declared (depth + 1) expansion
          -- any other non-parametric constructor: compare by unqualified
          -- name against a spec-declared data type
          Nothing -> Just (DData (lastSegment qualified))
        Nothing -> do
          { con, args } <- typeApp t
          guardJust (constructorName con == Just "Prim.Record")
          row <- Array.head args
          map DRecord (rowFields depth row)

  rowFields depth row = do
    o <- hush (asObject row)
    tag <- Object.lookup "tag" o >>= toString
    case tag of
      "RCons" -> do
        parts <- Object.lookup "contents" o >>= toArray
        case parts of
          [ l, fty, rest ] -> do
            label <- toString l
            more <- rowFields depth rest
            pure (Array.cons { label, base: declared (depth + 1) fty } more)
          _ -> Nothing
      -- the closed end, or an open tail: either way no more named fields
      "REmpty" -> Just []
      "TypeVar" -> Just []
      -- a row synonym, `Record Fields` with `type Fields = ( a :: Int )`
      "TypeConstructor" -> do
        name <- constructorName row
        expansion <- Map.lookup name synonyms
        rowFields (depth + 1) expansion
      -- anything else cannot be read; the record is not readable
      _ -> Nothing

  lastSegment s = fromMaybe s (Array.last (String.split (String.Pattern ".") s))

  constructorName t = do
    o <- hush (asObject t)
    tag <- Object.lookup "tag" o >>= toString
    guardJust (tag == "TypeConstructor")
    parts <- Object.lookup "contents" o >>= toArray
    case parts of
      [ modParts, name ] -> do
        ms <- toArray modParts
        mods <- traverse toString ms
        n <- toString name
        pure (joinWith "." mods <> "." <> n)
      _ -> Nothing

guardJust :: Boolean -> Maybe Unit
guardJust b = if b then Just unit else Nothing

-- | Nothing = spec agrees with (or cannot be checked against) the type.
-- | A type outside the readable fragment — a type variable, constrained,
-- | parameterized — is passed through silently: a spec may legitimately
-- | pin a monomorphic instance of a polymorphic function (trivial
-- | lifting), and the checker itself fails honestly on anything it cannot
-- | embed, so no silent blessing is possible here.
crossCheck :: SigMap -> String -> FnSpec -> Maybe String
crossCheck sigs name spec = case Map.lookup name sigs of
  Nothing -> Nothing -- not in docs.json (or not a value decl); nothing to say
  Just Nothing -> Nothing -- type not readable; the checker is the backstop
  Just (Just declaredTys) ->
    let
      specBases = map _.base spec.args <> [ spec.result.base ]
    in
      if Array.length declaredTys /= Array.length specBases then
        Just
          ( "spec has " <> show (Array.length specBases - 1)
              <> " argument(s) but the declared type has "
              <> show (Array.length declaredTys - 1)
          )
      else Array.findMap identity (Array.zipWith agreeAt declaredTys specBases)

-- | A position the cross-check could not read passes silently (a type
-- | variable a spec pins to Int), except where the spec says record: a
-- | record view is only checkable against a record, so failing to find one
-- | (a newtype, a synonym with arguments) is a mismatch, not a pass.
agreeAt :: Maybe Declared -> Base -> Maybe String
agreeAt = case _, _ of
  Nothing, BRecord _ -> Just "the spec says record, and the declared type does not resolve to a record type (a newtype, or a synonym with arguments?)"
  Nothing, _ -> Nothing
  Just d, b -> agree d b

-- | Does a spec base describe the declared type?
agree :: Declared -> Base -> Maybe String
agree = case _, _ of
  DInt, BInt -> Nothing
  DBool, BBool -> Nothing
  DData d, BData s | d == s -> Nothing
  DData d, BRecord _ -> Just ("the spec says record, and the declared type is " <> d <> " (a newtype or data type, or a synonym the cross-check could not expand)")
  DRecord declaredFields, BRecord specFields -> Array.findMap
    ( \sf -> case Array.find (\df -> df.label == sf.label) declaredFields of
        Nothing -> Just ("the spec's record names field " <> sf.label <> ", which the declared type does not have")
        Just { base: Nothing } -> Just ("field " <> sf.label <> " has a type lps cannot embed")
        Just { base: Just d } -> map (\msg -> "field " <> sf.label <> ": " <> msg) (agree d sf.base)
    )
    specFields
  _, _ -> Just "spec base types disagree with the declared type"
