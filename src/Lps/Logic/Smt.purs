-- | Render one obligation as an SMT-LIB2 script. The transport is text so
-- | every obligation is an inspectable, replayable artifact (ADR-004).
module Lps.Logic.Smt
  ( Query
  , render
  ) where

import Prelude

import Data.Array as Array
import Data.Maybe (Maybe(..))
import Data.String as String
import Data.String.CodeUnits (fromCharArray, toCharArray)
import Data.Tuple (Tuple(..))
import Lps.Logic (Op(..), Sort(..), Term(..), recordSortName)

type Query =
  { sorts :: Array String -- opaque data sorts to declare
  , funs :: Array { name :: String, args :: Array Sort, res :: Sort }
  , decls :: Array (Tuple String Sort)
  , assumps :: Array Term
  , goal :: Term
  }

-- | `Array` is reserved in SMT-LIB (the theory of arrays), so the
-- | PureScript Array sort gets a prefixed name at the solver boundary.
sortName :: String -> String
sortName = case _ of
  "Array" -> "PSArray"
  name -> name

smtSort :: Sort -> String
smtSort = case _ of
  SInt -> "Int"
  SBool -> "Bool"
  SData name -> sortName name
  SRecord _ -> recordSortName

smtOp :: Op -> String
smtOp = case _ of
  Add -> "+"
  Sub -> "-"
  Mul -> "*"
  Div -> "div"
  Mod -> "mod"
  And -> "and"
  Or -> "or"
  Eq -> "="
  Neq -> "distinct"
  Lt -> "<"
  Le -> "<="
  Gt -> ">"
  Ge -> ">="

-- | A name as an SMT-LIB symbol: bare when it is a simple symbol, otherwise
-- | quoted. PureScript names may contain an apostrophe (`n'`), which a
-- | simple symbol may not.
symbol :: String -> String
symbol name =
  if simple then name else "|" <> name <> "|"
  where
  cs = toCharArray name
  simple = case Array.head cs of
    Just c | not (c >= '0' && c <= '9') -> Array.all ok cs
    _ -> false
  ok c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
    || String.contains (String.Pattern (fromCharArray [ c ])) "~!@$%^&*_-+=<>.?/"

smtTerm :: Term -> String
smtTerm = case _ of
  TInt n
    | n < 0 -> "(- " <> show (negate n) <> ")"
    | otherwise -> show n
  TBool b -> show b
  TVar x -> symbol x
  TBin op l r -> "(" <> smtOp op <> " " <> smtTerm l <> " " <> smtTerm r <> ")"
  TNeg t -> "(- " <> smtTerm t <> ")"
  TNot t -> "(not " <> smtTerm t <> ")"
  TApp f args -> "(" <> symbol f <> " " <> Array.intercalate " " (map smtTerm args) <> ")"
  -- resolved by the parser; reaching here is a bug, and z3 will say so
  TSel l t -> "(unresolved-field-access " <> l <> " " <> smtTerm t <> ")"

-- | Validity of (assumps => goal) via unsatisfiability of (assumps && not goal).
-- | We always ask for a model; when the result is unsat, z3 answers the
-- | get-model with an error s-expression, which the driver ignores.
render :: Query -> String
render q = Array.intercalate "\n" $
  map (\s -> "(declare-sort " <> sortName s <> " 0)") q.sorts
    <> map funLine q.funs
    <> map declLine q.decls
    <> map (\t -> "(assert " <> smtTerm t <> ")") q.assumps
    <> [ "(assert (not " <> smtTerm q.goal <> "))"
       , "(check-sat)"
       , "(get-model)"
       ]
  where
  declLine (Tuple name sort) =
    "(declare-const " <> symbol name <> " " <> smtSort sort <> ")"

  funLine f =
    "(declare-fun " <> symbol f.name <> " ("
      <> Array.intercalate " " (map smtSort f.args)
      <> ") "
      <> smtSort f.res
      <> ")"
