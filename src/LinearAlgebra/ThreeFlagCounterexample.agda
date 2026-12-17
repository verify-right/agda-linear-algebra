{-# OPTIONS --safe --without-K #-}
-- Regression: three flags have no nonnegative joint table.
-- In 𝔽₂² take the flags 𝔽₂² ⊇ ker a ⊇ 0, 𝔽₂² ⊇ ker b ⊇ 0, 𝔽₂² ⊇ ker c ⊇ 0 for
-- a = (1,0), b = (0,1), c = (1,1) (three distinct lines). With R = dim of the intersection,
-- the inclusion–exclusion cell at the corner is
--   R(0,0,0) − R(1,0,0) − R(0,1,0) − R(0,0,1) + R(1,1,0) + R(1,0,1) + R(0,1,1) − R(1,1,1)
--   = 2 − 3 + 0 − 0 = −1,
-- stated subtraction-free as `positive-terms` = 2 < 3 = `negative-terms`. For two flags the
-- corresponding cell is nonnegative (`FlagTable.two-flag`).
module LinearAlgebra.ThreeFlagCounterexample where

open import Data.Nat.Base using (ℕ; _+_; _<_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst₂)
open import Freyd.F2 using (F; o; i; isField; inverse)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)

a b c : Fin 2 → F
a zero = i
a (suc _) = o
b zero = o
b (suc _) = i
c _ = i

private
  none : Matrix 0 2
  none ()
  one : (Fin 2 → F) → Matrix 1 2
  one x _ = x
  two : (Fin 2 → F) → (Fin 2 → F) → Matrix 2 2
  two x y zero = x
  two x y (suc _) = y
  three : Matrix 3 2
  three zero = a
  three (suc zero) = b
  three (suc (suc _)) = c

positive-terms : Solve.nullity none + Solve.nullity (two a b) + Solve.nullity (two a c) + Solve.nullity (two b c) ≡ 2
positive-terms = refl

negative-terms : Solve.nullity (one a) + Solve.nullity (one b) + Solve.nullity (one c) + Solve.nullity three ≡ 3
negative-terms = refl

negative-cell : Solve.nullity none + Solve.nullity (two a b) + Solve.nullity (two a c) + Solve.nullity (two b c)
  < Solve.nullity (one a) + Solve.nullity (one b) + Solve.nullity (one c) + Solve.nullity three
negative-cell = subst₂ _<_ (Relation.Binary.PropositionalEquality.sym positive-terms) (Relation.Binary.PropositionalEquality.sym negative-terms) (s≤s (s≤s (s≤s z≤n)))
  where import Relation.Binary.PropositionalEquality
