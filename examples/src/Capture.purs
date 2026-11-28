-- | Name capture between spec binders and code names (found by the Mini's
-- | review, 2026-11-28; on main since Phase 1). Every UNSAFE case here was
-- | SAFE before the fix. See Capture.lps.
module Capture where

import Prelude

-- `_` compiles to a parameter named `v`
zero :: Int -> Int
zero _ = 0

first :: Int -> Int -> Int
first n _ = n

firstNamed :: Int -> Int -> Int
firstNamed n m = n

geq :: Int -> Int -> Int
geq _ _ = 0

-- the caller's variable is named like the callee's second binder
callCap :: Int -> Int
callCap y = geq y 3

inc :: Int -> Int
inc x = x + 1

-- the caller's variable is named like the callee's result binder
callRes :: Int -> Int
callRes r = inc r

-- a let that rebinds a name already in scope
shadow :: Int -> Int
shadow n = let n' = n + 1 in n'

-- a constructor pattern whose names are the measure's parameters, crossed
data P = P Int Int

fstOf :: P -> Int
fstOf (P b a) = b

sndOf :: P -> Int
sndOf (P b a) = a
