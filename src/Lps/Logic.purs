-- | The refinement logic: Boolean-sorted terms double as predicates.
-- | Kept inside QF_LIA so Z3 is a decision procedure (ADR-005).
module Lps.Logic
  ( Sort(..)
  , Op(..)
  , Term(..)
  , tTrue
  , conj
  , subst
  , substAll
  , freeVars
  , apps
  , sortOf
  , pretty
  , selName
  , selSort
  , recordSortName
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.Tuple (Tuple(..))

data Sort
  = SInt
  | SBool
  -- | An opaque, SMT-declared sort for a user data type (Phase 2:
  -- | constructors are not modelled directly; measures characterize them).
  | SData String
  -- | A record, seen through the fields a spec names (a view: the value may
  -- | have more). Fields are sorted by label. Every record shares one opaque
  -- | SMT sort; a field is an uninterpreted selector keyed by label and sort.
  | SRecord (Array (Tuple String Sort))

derive instance Eq Sort

instance Show Sort where
  show = case _ of
    SInt -> "Int"
    SBool -> "Boolean"
    SData name -> name
    SRecord fields -> "{ " <> Array.intercalate ", " (map (\(Tuple l s) -> l <> " :: " <> show s) fields) <> " }"

-- | The one SMT sort every record value has.
recordSortName :: String
recordSortName = "Record"

-- | The selector for field `label` of sort `sort`. The sort is part of the
-- | name, so two record types that share a label at different sorts never
-- | share a selector. Records nested in records are not supported, so a
-- | field's sort is never a record.
selName :: String -> Sort -> String
selName label sort = "fld$" <> label <> "$" <> tag sort
  where
  tag = case _ of
    SInt -> "Int"
    SBool -> "Bool"
    SData d -> "D$" <> d
    SRecord _ -> "Rec"

-- | The result sort of a selector, recovered from its name.
selSort :: String -> Maybe Sort
selSort name = case String.split (String.Pattern "$") name of
  [ "fld", _, "Int" ] -> Just SInt
  [ "fld", _, "Bool" ] -> Just SBool
  [ "fld", _, "D", d ] -> Just (SData d)
  _ -> Nothing

-- | The label of a selector, for printing.
selLabel :: String -> Maybe String
selLabel name = case String.split (String.Pattern "$") name of
  [ "fld", l, _ ] -> Just l
  [ "fld", l, _, _ ] -> Just l
  _ -> Nothing

data Op
  = Add
  | Sub
  | Mul
  | Div
  | Mod
  | And
  | Or
  | Eq
  | Neq
  | Lt
  | Le
  | Gt
  | Ge

derive instance Eq Op

data Term
  = TInt Int
  | TBool Boolean
  | TVar String
  | TBin Op Term Term
  | TNeg Term
  | TNot Term
  -- | Application of an uninterpreted function (a measure, or an
  -- | auto-generated is<Ctor> discriminator).
  | TApp String (Array Term)
  -- | `t.label` as written in a spec, before the parser resolves it to a
  -- | selector application (it needs the record's sort to do that). Never
  -- | reaches the verifier.
  | TSel String Term

derive instance Eq Term

tTrue :: Term
tTrue = TBool true

conj :: Array Term -> Term
conj ts = case Array.uncons (Array.filter (_ /= tTrue) ts) of
  Nothing -> tTrue
  Just { head, tail } -> foldl (TBin And) head tail

-- | Capture-free substitution: our terms have no binders.
subst :: String -> Term -> Term -> Term
subst x replacement = go
  where
  go = case _ of
    t@(TInt _) -> t
    t@(TBool _) -> t
    t@(TVar y) -> if y == x then replacement else t
    TBin op l r -> TBin op (go l) (go r)
    TNeg t -> TNeg (go t)
    TNot t -> TNot (go t)
    TApp f args -> TApp f (map go args)
    TSel l t -> TSel l (go t)

-- | Simultaneous substitution. Substituting one binder at a time captures:
-- | with x := y then y := 3, `y >= x` becomes `3 >= 3`, not `3 >= y`.
-- | Every multi-binder instantiation goes through here.
substAll :: Array (Tuple String Term) -> Term -> Term
substAll pairs = go
  where
  table = Map.fromFoldable pairs
  go = case _ of
    t@(TInt _) -> t
    t@(TBool _) -> t
    t@(TVar y) -> fromMaybe t (Map.lookup y table)
    TBin op l r -> TBin op (go l) (go r)
    TNeg t -> TNeg (go t)
    TNot t -> TNot (go t)
    TApp f args -> TApp f (map go args)
    TSel l t -> TSel l (go t)

freeVars :: Term -> Set String
freeVars = case _ of
  TInt _ -> Set.empty
  TBool _ -> Set.empty
  TVar x -> Set.singleton x
  TBin _ l r -> freeVars l <> freeVars r
  TNeg t -> freeVars t
  TNot t -> freeVars t
  TApp _ args -> Array.foldMap freeVars args
  TSel _ t -> freeVars t

-- | Every uninterpreted application occurring in a term.
apps :: Term -> Array { fn :: String, args :: Array Term }
apps = case _ of
  TInt _ -> []
  TBool _ -> []
  TVar _ -> []
  TBin _ l r -> apps l <> apps r
  TNeg t -> apps t
  TNot t -> apps t
  TApp fn args -> [ { fn, args } ] <> Array.foldMap apps args
  TSel _ t -> apps t

opResultSort :: Op -> Sort
opResultSort = case _ of
  Add -> SInt
  Sub -> SInt
  Mul -> SInt
  Div -> SInt
  Mod -> SInt
  _ -> SBool

-- | `funs` maps uninterpreted function names to their result sorts.
sortOf :: Map String Sort -> Map String Sort -> Term -> Maybe Sort
sortOf funs env = case _ of
  TInt _ -> Just SInt
  TBool _ -> Just SBool
  TVar x -> Map.lookup x env
  TBin op _ _ -> Just (opResultSort op)
  TNeg _ -> Just SInt
  TNot _ -> Just SBool
  TApp f _ -> case Map.lookup f funs of
    Just s -> Just s
    Nothing -> selSort f
  TSel _ _ -> Nothing

prettyOp :: Op -> String
prettyOp = case _ of
  Add -> "+"
  Sub -> "-"
  Mul -> "*"
  Div -> "/"
  Mod -> "%"
  And -> "&&"
  Or -> "||"
  Eq -> "=="
  Neq -> "/="
  Lt -> "<"
  Le -> "<="
  Gt -> ">"
  Ge -> ">="

pretty :: Term -> String
pretty = case _ of
  TInt n -> show n
  TBool b -> show b
  TVar x -> x
  TBin op l r -> "(" <> pretty l <> " " <> prettyOp op <> " " <> pretty r <> ")"
  TNeg t -> "(- " <> pretty t <> ")"
  TNot t -> "(not " <> pretty t <> ")"
  TApp f [ arg ] | Just l <- selLabel f -> pretty arg <> "." <> l
  TApp f args -> "(" <> f <> " " <> Array.intercalate " " (map pretty args) <> ")"
  TSel l t -> pretty t <> "." <> l
