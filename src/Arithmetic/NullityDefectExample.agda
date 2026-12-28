{-# OPTIONS --safe --without-K #-}
-- Nullity is not additive along a composite: the correction of `Arithmetic.NullityDefect` computed over 𝔽₂.
--
-- Over 𝔽₂ take f : 𝔽² → 𝔽² the projection onto the first coordinate and g : 𝔽² → 𝔽² the projection onto the second.
-- Then g ∘ f = 0, so nullity (g ∘ f) = 2 while nullity g + nullity f = 1 + 1, and the correction is 0: nullity is
-- additive here. Replacing g by the projection onto the *first* coordinate gives g ∘ f = f, nullity 1 against
-- 1 + 1 = 2, so the correction is 1 — the dimension of the part of ker g that the image of f misses. Both values are
-- computed by `refl`.
module Arithmetic.NullityDefectExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (i; o; isField; inverse; nontrivial)
open import Arithmetic.NullityDefect isField inverse nontrivial using (Map; δ; corr; compose)

-- The projection onto the first coordinate, as a 2 × 2 matrix.
first : Map 2 2
first zero zero = i
first zero (suc zero) = o
first (suc zero) _ = o

-- The projection onto the second coordinate.
second : Map 2 2
second zero _ = o
second (suc zero) zero = o
second (suc zero) (suc zero) = i

-- Each projection kills one dimension.
δ-first : δ first ≡ 1
δ-first = refl

δ-second : δ second ≡ 1
δ-second = refl

-- Composing the two projections gives the zero map: nullity 2 = 1 + 1, no correction.
δ-zero : δ (compose second first) ≡ 2
δ-zero = refl

corr-additive : corr second first ≡ 0
corr-additive = refl

-- Composing a projection with itself gives the projection: nullity 1 < 1 + 1, correction 1.
δ-idempotent : δ (compose first first) ≡ 1
δ-idempotent = refl

corr-strict : corr first first ≡ 1
corr-strict = refl
