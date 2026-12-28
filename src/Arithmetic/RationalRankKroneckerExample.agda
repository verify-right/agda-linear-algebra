{-# OPTIONS --safe --without-K #-}
-- Rank of Kronecker products of small rational matrices.
--
--   A = [[1,2],[2,4]] = c · cᵀ with c = (1,2)ᵀ has rank 1.
--   B = [[1,2],[3,4]] has determinant −2, so rank 2.
--   A ⊗ B is 4 × 4 of rank 1 · 2 = 2, and A ⊗ A ⊗ A (`power 3 A`) has rank 1³ = 1.
-- The ranks are certified by factorizations (`rank-of-factor`); the entries are computed by `refl`.
module Arithmetic.RationalRankKroneckerExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -_)
open import Data.Rational.Base using (ℚ)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.RationalRankBound using (rank-of-factor)
open import Arithmetic.RationalRankKronecker using (rank-⊗; rank-power)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix; _·_; I)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing) using (_⊗_; power)

c : Matrix 2 1
c zero _ = ι (+ 1)
c (suc zero) _ = ι (+ 2)

cᵀ : Matrix 1 2
cᵀ _ y = c y zero

A : Matrix 2 2
A = c · cᵀ

B₀ : Matrix 2 2
B₀ zero zero = ι (+ 1)
B₀ zero (suc zero) = ι (+ 2)
B₀ (suc zero) zero = ι (+ 3)
B₀ (suc zero) (suc zero) = ι (+ 4)

B : Matrix 2 2
B = B₀ · I

rank-A : Rank A 1
rank-A = rank-of-factor c cᵀ (λ _ _ → refl) (λ _ → zero) (λ _ → zero) (λ ())

rank-B : Rank B 2
rank-B = rank-of-factor B₀ I (λ _ _ → refl) (λ a → a) (λ a → a) (λ ())

rank-A⊗B : Rank (A ⊗ B) 2
rank-A⊗B = rank-⊗ rank-A rank-B

rank-A³ : Rank (power 3 A) 1
rank-A³ = rank-power 3 rank-A

-- Entries: (A ⊗ B)((1,1),(1,1)) = 4 · 4 and (A ⊗ B)((0,1),(1,0)) = 2 · 3.
entry-1 : (A ⊗ B) (suc (suc (suc zero))) (suc (suc (suc zero))) ≡ ι (+ 16)
entry-1 = refl

entry-2 : (A ⊗ B) (suc zero) (suc (suc zero)) ≡ ι (+ 6)
entry-2 = refl
