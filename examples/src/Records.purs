-- | Records corpus (stage C of the many-notations exhibit; docs/PLAN.md,
-- | "Validating the research phases"). Every function here is small enough
-- | that its verdict is a reader's judgement, not a theorem. The expected
-- | verdict and, for the traps, the unsound shortcut each one guards
-- | against are in Records.lps beside each spec.
module Records where

import Prelude

type Zone = { id :: Int, target_temp :: Int, hysteresis :: Int, window_open :: Boolean }

-- reading fields of a refined record

lowOf :: Zone -> Int
lowOf z = z.target_temp - z.hysteresis

lowTooStrong :: Zone -> Int
lowTooStrong z = z.target_temp - z.hysteresis

-- record literals are matched by label, not by position

mk :: Int -> Int -> { a :: Int, b :: Int }
mk x y = { a: x, b: y }

mkSwapped :: Int -> Int -> { a :: Int, b :: Int }
mkSwapped x y = { b: x, a: y }

-- record update

swapAB :: { a :: Int, b :: Int } -> { a :: Int, b :: Int }
swapAB r = r { a = r.b, b = r.a }

swapCaptured :: { a :: Int, b :: Int } -> { a :: Int, b :: Int }
swapCaptured r = r { a = r.b, b = r.a }

bumpA :: { a :: Int, b :: Int } -> { a :: Int, b :: Int }
bumpA r = r { a = r.a + 1 }

bumpClaimsB :: { a :: Int, b :: Int } -> { a :: Int, b :: Int }
bumpClaimsB r = r { a = r.a + 1 }

-- record patterns

sumPat :: { a :: Int, b :: Int } -> Int
sumPat { a, b } = a + b

sumPatBad :: { a :: Int, b :: Int } -> Int
sumPatBad { a, b } = a + b

-- an open row, read only: the spec is a view of the fields it names

firstOf :: forall r. { a :: Int | r } -> Int
firstOf r = r.a

callWide :: Int -> Int
callWide n = firstOf { a: n, c: true }

needsPos :: forall r. { a :: Int | r } -> Int
needsPos r = r.a

callNeg :: Int -> Int
callNeg _ = needsPos { a: 0, c: true }

-- no frame beyond the view: a field the callee's spec does not name is
-- not known to survive the call

reset :: { a :: Int, b :: Int } -> { a :: Int, b :: Int }
reset r = r { b = 0 }

keepsB :: { a :: Int, b :: Int } -> Int
keepsB x = (reset x).b

-- a decoder: records inside a data type, stated by name

data Decoded = Rejected | Accepted Zone

decode :: forall r. { id :: Int, target_temp :: Int, hysteresis :: Int, window_open :: Boolean | r } -> Decoded
decode row =
  if 50 <= row.target_temp && row.target_temp <= 300 && 1 <= row.hysteresis && row.hysteresis <= 30 then
    Accepted { id: row.id, target_temp: row.target_temp, hysteresis: row.hysteresis, window_open: row.window_open }
  else Rejected

decodeSwapped :: forall r. { id :: Int, target_temp :: Int, hysteresis :: Int, window_open :: Boolean | r } -> Decoded
decodeSwapped row =
  if 50 <= row.target_temp && row.target_temp <= 300 && 1 <= row.hysteresis && row.hysteresis <= 30 then
    Accepted { id: row.hysteresis, target_temp: row.target_temp, hysteresis: row.id, window_open: row.window_open }
  else Rejected

-- a refined constructor field is an invariant of the data type: proved
-- where the value is built, assumed where it is matched

data Checked = Unchecked | Checked Zone

checkZone :: Zone -> Checked
checkZone z =
  if 50 <= z.target_temp && z.target_temp <= 300 && 1 <= z.hysteresis && z.hysteresis <= 30 then Checked z
  else Unchecked

checkZoneLax :: Zone -> Checked
checkZoneLax z =
  if 50 <= z.target_temp && z.target_temp <= 300 then Checked z
  else Unchecked

lowOfChecked :: Checked -> Int
lowOfChecked = case _ of
  Checked z -> z.target_temp - z.hysteresis
  Unchecked -> 20

lowOfCheckedBad :: Checked -> Int
lowOfCheckedBad = case _ of
  Checked z -> z.target_temp - z.hysteresis
  Unchecked -> 20

-- an update written directly inside a constructor argument (purs binds the
-- record with a let first)

clearWindow :: Checked -> Checked
clearWindow = case _ of
  Checked z -> Checked (z { window_open = false })
  Unchecked -> Unchecked

zeroHysteresis :: Checked -> Checked
zeroHysteresis = case _ of
  Checked z -> Checked (z { hysteresis = 0 })
  Unchecked -> Unchecked

-- a builder with no spec: the invariant it skips would be assumed at
-- every match, so it must be reported

forge :: Int -> Checked
forge n = Checked { id: n, target_temp: 0, hysteresis: 0, window_open: false }

-- record types the cross-check must resolve, or refuse

type Open r = { a :: Int | r }

viaOpenSynonym :: forall r. Open r -> Int
viaOpenSynonym r = r.a

newtype Wrapped = Wrapped { a :: Int }

viaNewtype :: Wrapped -> Int
viaNewtype (Wrapped r) = r.a

type Fields = ( a :: Int, b :: Int )

viaRowSynonym :: Record Fields -> Int
viaRowSynonym r = r.a

-- honest failures: never a silent pass

missingField :: { a :: Int } -> Int
missingField r = r.a

readsOutside :: { a :: Int, b :: Int } -> Int
readsOutside r = r.b

withName :: Int -> { a :: Int, name :: String }
withName n = { a: n, name: "zone" }
