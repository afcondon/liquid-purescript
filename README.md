# Liquid PureScript

Liquid Haskell-style refinement type verification for PureScript, as an
external tool over CoreFn — no compiler fork. Written in PureScript; solves
with Z3.

You write ordinary PureScript; a sibling `.lps` file refines the types of
the functions you care about; `lps verify` proves the refinements hold or
shows a counterexample.

```purescript
-- Demo.purs
abs :: Int -> Int
abs n = if n > 0 then n else 0 - n

bad :: Int -> Int
bad n = n - 1
```

```
-- Demo.lps
type Nat = { v : Int | v >= 0 }

abs :: Int -> Nat
bad :: Int -> Nat
```

```
$ make verify
Demo.abs  ✓ SAFE
Demo.bad  ✗ UNSAFE
    at src/Demo.purs:9:9
    cannot prove: ((n - 1) >= 0)
    counterexample: n = 0
```

## Status

**Phase 1 core** (2026-07-04): first-order `Int`/`Boolean` functions with
if/guards/case (including multi-alternative Int-literal cases), `let`,
dependent specs across argument binders
(`clamp :: {lo:Int} -> {hi:Int|hi>=lo} -> ...`), **calls to spec'd
functions** (preconditions checked at the call site, postconditions assumed
— see `callBad` refute below), **recursion** (assumes the function's own
spec), and **`assume` specs** for imported/FFI functions. `--smt2-dir`
dumps every obligation as a replayable artifact. Everything outside the
fragment reports UNSUPPORTED, never a silent pass. See `docs/PLAN.md` for
architecture, semantics, and the phased roadmap.

```
P1.callBad  ✗ UNSAFE
    at src/P1.purs:21:13
    cannot prove: (n >= 0)
    counterexample: n = (- 1)
```

**Phase 2 first cut** (same day): user data types with **measures** —
declare the shape and a logic-level measure in the spec file, and the
verifier reasons inductively about constructors:

```
-- P2.lps
data IntList = INil | ICons Int IntList

measure len :: IntList -> { v : Int | v >= 0 }
  INil = 0
  ICons x xs = 1 + len xs

count  :: { l : IntList } -> { v : Int | v == len l }
append :: { a : IntList } -> { b : IntList } -> { v : IntList | len v == len a + len b }
```

Both prove (`count` by assuming its own spec at the recursive call;
`append` through constructor-application facts), and the version of
`count` that forgets the `+ 1` refutes with a countermodel.

**Arrays** work through a built-in `length` measure (element types are
erased — only length is visible to the logic) plus trusted specs for
`Data.Array` functions in `lib/arrays.lps`:

```
mid :: { xs : Array | length xs > 0 } -> { v : Int | v >= 0 && v < length xs }
```

proves (`mid xs = length xs / 2`), and the same body without the
non-empty precondition refutes with the empty array.

**Records** (2026-11-28, stage C of the many-notations exhibit). A record
type is a base, and its fields may be refined:

```
type Zone = { id :: Int
            , target_temp :: { v : Int | 50 <= v && v <= 300 }
            , hysteresis :: { v : Int | 1 <= v && v <= 30 } }

lowOf :: Zone -> { v : Int | v >= 20 }
bump  :: { r : { a :: Int, b :: Int } } -> { v : { a :: Int, b :: Int } | v.a == r.a + 1 && v.b == r.b }
```

Record literals, field access (`r.a`, also in specs), update and record
patterns are verified. A spec's record type is a **view**: it names the
fields the spec reasons about, and the PureScript type may have more,
including an open row (`forall r. { a :: Int | r }`) and fields of types
the logic cannot hold (a `String`). Fields outside the view are never
embedded, so nothing is known about them; code that reads one is refused,
not guessed at. An update evaluates every new value against the old record,
and carries over the viewed fields it does not name. A constructor field's
refinement is an **invariant** of the data type: proved where the
constructor is applied, assumed where it is matched (`data Checked =
Checked Zone`); values from `assume`d or FFI functions are trusted to
satisfy it. The `docs.json` cross-check requires every field a spec names to
exist in the declared type at the same base, expanding type synonyms from
other modules, so a renamed column fails before solving.

In the logic every record is a value of one opaque sort and each field is
an uninterpreted selector keyed by label and sort, so the fragment stays
quantifier-free. Not yet: records nested in records, quoted labels, a frame
rule for an open row's tail (parametricity would give one; the checker
keeps no facts across a call beyond what the callee's spec states), and
generic record code (`Record.insert`, `IsSymbol`), which needs type classes.
Counterexamples print a record as an opaque value, not its fields. A `let` inside an expression is supported (purs writes
`Checked (z { b = 0 })` with one). A function with no spec that builds a
value whose constructor fields carry refinements is reported **NOT
VERIFIED**, since every match would assume what it never proved. The
cross-check refuses a record spec against a declared type it cannot resolve
to a record (a newtype, a synonym with arguments) rather than passing it.

`examples/src/Records.{purs,lps}` is the acceptance corpus, written before
the implementation: 10 SAFE, 10 UNSAFE and 3 UNSUPPORTED cases, each small
enough to judge by eye, and six named **traps**, each an unsound shortcut
that would turn an expected UNSAFE into SAFE: literal fields matched by
position, alias capture in an update, an update leaking into another field,
a frame beyond what a callee's spec states, a constructor field's
refinement left unchecked, and the exhibit's id/hysteresis swap in a
decoder. All of them refute.

## Requirements

purs 0.15.x, spago@next, node, and a `z3` binary on the PATH.

## Usage

```sh
make examples          # compile examples/ to CoreFn (spago backend trick)
make verify            # verify every example module that has a .lps spec
make test              # golden test
make bundle            # standalone bin/lps.mjs (node, no spago needed)
```

Direct invocation:

```sh
lps verify     --output <dir> <ModuleName> [--spec <file.lps>]
               [--include <file.lps>]... [--smt2-dir <dir>]
lps verify-all --output <dir> [--include <file.lps>]... [--smt2-dir <dir>]
```

(`lps` = `spago run --` or `node bin/lps.mjs` after `make bundle`.)

- The spec file defaults to the module's source path with `.purs` → `.lps`;
  `verify-all` scans the output directory and verifies every module whose
  spec file exists.
- `--include` prepends shared spec corpora — start with `lib/prelude.lps`
  (trusted `assume` specs for `min`, `max`, `abs`, `signum`, `clamp` on Int).
- Specs are cross-checked against the module's `docs.json` type signatures:
  arity or base-type disagreement fails the function before any solving.
- `--smt2-dir` dumps every obligation as a replayable `.smt2` artifact.

To emit CoreFn from any spago project, add a backend to its `spago.yaml`
(this is how `examples/` is set up):

```yaml
workspace:
  backend:
    cmd: "true"   # no-op: just emit corefn.json
```

To verify on every build instead, make the verifier the backend:

```yaml
workspace:
  backend:
    cmd: "node"
    args: [ "../bin/lps.mjs", "verify-all", "--output", "output",
            "--include", "../lib/prelude.lps" ]
```
