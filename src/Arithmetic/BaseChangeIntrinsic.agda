{-# OPTIONS --safe --without-K #-}
-- Intrinsic base change versus realised images: 2ℤ ⊆ ℤ reduced modulo 2.
-- Intrinsic: 2ℤ is free of rank 1 (one generator, no relations), so 𝔽₂ ⊗ 2ℤ has dimension
--   generators − rank (reduced relations) = 1 − rank (0 × 1) = 1                       (`intrinsic`).
-- Realised: the image of 𝔽₂ ⊗ 2ℤ → 𝔽₂ ⊗ ℤ is spanned by the reduced inclusion matrix [2 mod 2] = [0],
-- so it has dimension rank [0] = 0                                                      (`realised`).
-- Base change preserves cokernel presentations (intrinsic dimension) but not images.
module Arithmetic.BaseChangeIntrinsic where

open import Data.Nat.Base using (_∸_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (o; isField; inverse)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)

relations : Matrix 0 1
relations ()

inclusion : Matrix 1 1
inclusion _ _ = o

intrinsic : 1 ∸ Solve.rank relations ≡ 1
intrinsic = refl

realised : Solve.rank inclusion ≡ 0
realised = refl
