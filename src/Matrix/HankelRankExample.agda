{-# OPTIONS --safe --without-K #-}
-- Hankel matrix of sₖ = u·Rᵏ·v over 𝔽₇ with R = [[0,1],[1,0]], u = v = (1,0):
-- s = 1, 0, 1, 0, …; the 3 × 3 Hankel matrix has rank at most 2 by `hankel-rank`.
module Matrix.HankelRankExample where

open import Data.Nat.Base using (_≤_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Ring.FiniteTable
open import Data.Fin.Properties using (_≟_)

𝔽₇ : CommutativeRing _ _
𝔽₇ = ring (modular 6) (from-yes (laws? (modular 6)))

open CommutativeRing 𝔽₇ using (isCommutativeRing; _*_; 1#)

inverse : ∀ x → x ≢ 0F → ∃ λ y → x * y ≡ 1#
inverse 0F nz with () ← nz refl
inverse 1F _ = 1F , refl
inverse 2F _ = 4F , refl
inverse 3F _ = 5F , refl
inverse 4F _ = 2F , refl
inverse 5F _ = 3F , refl
inverse 6F _ = 6F , refl

R : Fin 2 → Fin 2 → Fin 7
R 0F 0F = 0F
R 0F 1F = 1F
R 1F 0F = 1F
R 1F 1F = 0F

e₀ : Fin 2 → Fin 7
e₀ 0F = 1F
e₀ 1F = 0F

open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (module Solve)
open import Matrix.HankelRank isCommutativeRing inverse (λ ()) R e₀ e₀

-- s₀ = 1, s₁ = 0, s₂ = 1.
s₀ : s 0 ≡ 1F
s₀ = refl

s₁ : s 1 ≡ 0F
s₁ = refl

s₂ : s 2 ≡ 1F
s₂ = refl

hankel-entry : hankel 3 3 0F 2F ≡ 1F
hankel-entry = refl

rank-bound : Solve.rank (hankel 3 3) ≤ 2
rank-bound = hankel-rank 3 3

-- Some nonzero c ∈ 𝔽₇³ annihilates every window of the first 6 terms.
window-relation : _
window-relation = realization-dependence 4
