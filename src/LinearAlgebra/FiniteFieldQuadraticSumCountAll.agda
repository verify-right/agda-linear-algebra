{-# OPTIONS --safe --without-K #-}
-- The closed point count of y² = f₀(x) over every extension F_{q^(r+1)} of F = F_q.
--
-- For f₀ = X^(m₀+1) + Σ_{i ≤ m₀} g₀ i Xⁱ (m₀ = 2j), q = p^a with p = 2k + 1 prime and p·1 = 0 in F,
-- q = 2h + 1 and −1 ≠ 1 in F (`FiniteFieldOddFacts.Base` derives h and `neg-F` from p, k, a), and the tower
-- `LinearAlgebra.FiniteFieldMonicTower.Ext` (the field F[X]/(π_r) for the monic irreducible π_r of degree r + 1 from
-- `monic-irreducible-exists`):
--   * `AA r`: the number of pairs (x, y) ∈ K_r² with y² = f₀(x);
--   * `count`: AA r = q^(r+1) + Sdiv (r+1), for every r, Sdiv = `FiniteFieldQuadraticSumSeries.Sdiv`.
-- This is `FiniteFieldQuadraticSumCountAt.count-at` at eg = r. Its hypothesis is `conj r`, from
-- `FiniteFieldQuadraticSumRoots` in the tower of degree r + 1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Mult using () renaming (_×_ to mult)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; proj₁; proj₂; _,_)
open import Data.Integer.Base as ℤ using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym)
import LinearAlgebra.FiniteFieldQuadraticSumCountAt as CountAt
import Matrix.Resultant as Resultant

module LinearAlgebra.FiniteFieldQuadraticSumCountAll {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (p k a : ℕ) (prime : Prime p) (p≡ : p ≡ suc (k + k)) (card-F : suc q₀ ≡ p ^ a)
  (charF : mult (CommutativeRing.semiring (record { isCommutativeRing = isFieldF })) p 𝟙 ≡ 𝟘)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ q₀) (neg-F : (⊖ 𝟙) ≢ 𝟙)
  (m₀ : ℕ) (g₀ : ℕ → Fin (suc q₀)) (j : ℕ) (m₀≡ : m₀ ≡ j + j)
  where

open import Algebra.Polynomial.MonicGauss isFieldF FinP._≟_ inverseF 1≢0F {q = suc q₀} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (monic-irreducible-exists)

import Algebra.Polynomial.MonicFactor isFieldF FinP._≟_ inverseF 1≢0F as MFac
open MFac.Search (λ x → x) (λ x → x) (λ _ → refl) using (monicAt)

import LinearAlgebra.FiniteFieldQuadraticSumSeries isFieldF inverseF 1≢0F h h>0 odd-F neg-F m₀ g₀ j m₀≡ as QLS
import LinearAlgebra.FiniteFieldQuadraticSumRoots as Roots

module At (r : ℕ) = CountAt isFieldF inverseF 1≢0F (monicAt (suc r) (proj₁ (monic-irreducible-exists r))) r (proj₂ (monic-irreducible-exists r))
  p k a prime p≡ card-F charF h h>0 odd-F neg-F m₀ g₀ j m₀≡ (Resultant.monic isFieldF m₀ g₀) refl

-- Sdiv n = Σ_{deg π ∣ n} deg π · w(π)^(n/deg π); independent of the tower.
Sdiv : ℕ → ℤ
Sdiv = QLS.Sdiv

AA : ℕ → ℕ
AA = At.AA

private
  module R (r : ℕ) = Roots isFieldF inverseF 1≢0F (monicAt (suc r) (proj₁ (monic-irreducible-exists r))) r
    (proj₂ (monic-irreducible-exists r)) p a prime card-F charF (Resultant.monic isFieldF m₀ g₀)

conj : ∀ r → At.Conj r
conj r = R.RK r , R.norm-res-root r , R.res-embed r

-- #{(x, y) ∈ K_r² : y² = f₀(x)} = q^(r+1) + Sdiv (r+1), for every r.
count : ∀ r → ℤ.+ AA r ≡ ℤ.+ (suc q₀ ^ suc r) ℤ.+ Sdiv (suc r)
count r = At.count-at r (conj r)

import Algebra.Polynomial.Base isFieldF as PF

raw : ℕ → PF.Poly → ℤ
raw = At.raw

via : ∀ r p → Resultant.monic isFieldF m₀ g₀ PF.≈ₚ p → ℤ.+ AA r ≡ raw r p
via r = At.AA-via r
