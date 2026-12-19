{-# OPTIONS --safe --without-K #-}
-- The attained generator bound at p = 2 for A = [[2, 4], [6, 8]] over ℤ.
--
-- The pivots of A are 2 and 4 up to sign, so M = coker A has 2-adic exponents 1 and 2 and length 3.
-- For k = 1 the bound is the largest exponent, 2 (`top-value`). The generator constructed by
-- `Algebra.SubmoduleLengthAttained.generators` leaves a quotient of length 1 (`quotient-length`).
-- The exponents of A are computed by evaluation; the quotient length is `attained`, for every Smith form of the stack.
module Algebra.SubmoduleLengthAttainedExample where

open import Data.Nat.Base using (ℕ; _<_; s≤s; z≤n)
import Algebra.Bundles
import Data.Nat.Properties as NP
open import Data.Nat.Primality using (prime?)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Integer.EuclideanInstance using (euclidean; measure)
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.BlockCat (Algebra.Bundles.CommutativeRing.semiring ZP.+-*-commutativeRing) using (vcat)
import Algebra.EuclideanSmith ZP.+-*-commutativeRing euclidean measure as S
open import Algebra.SmithDivisors ZP.+-*-commutativeRing using (factor)
open import Algebra.SmithLocalExponents ZP.+-*-commutativeRing using (vsum)
open import Algebra.SubmoduleLengthAttained ZP.+-*-commutativeRing euclidean measure
import Algebra.UniformizerValuationInteger as Z

A : Matrix 2 2
A zero zero = + 2
A zero (suc zero) = + 4
A (suc zero) zero = + 6
A (suc zero) (suc zero) = + 8

U₂ = Z.ℤ-uniformizer 0 (toWitness {a? = prime? 2} _)

r : S.Result A
r = S.smith A

full : Full r 2
full 0 _ ()
full 1 _ ()
full (ℕ.suc (ℕ.suc i)) (s≤s (s≤s ()))

top-value : top U₂ {j = 1} {k = 1} r NP.≤-refl full ≡ 2
top-value = refl

G : Matrix 1 2
G = generators U₂ {j = 1} {k = 1} r NP.≤-refl full

-- Every Smith form t of [G ; A] has 2-adic exponent sum 1.
quotient-length : (t : S.Result (vcat G A)) (nz′ : Full t 2) → vsum U₂ (factor (S.Result.normal t)) 2 nz′ ≡ 1
quotient-length t nz′ = trans (attained U₂ {j = 1} {k = 1} r NP.≤-refl full t nz′) first-exponent
  where
  first-exponent : vsum U₂ (factor (S.Result.normal r)) 1 (λ i lt → full i (NP.<-≤-trans lt (NP.m≤m+n 1 1))) ≡ 1
  first-exponent = refl
