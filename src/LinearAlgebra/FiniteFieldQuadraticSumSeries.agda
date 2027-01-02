{-# OPTIONS --safe --without-K #-}
-- The sums Sdiv n = Σ_{deg π ∣ n} deg π · w(π)^(n / deg π) of `Matrix.QuadraticLSeries` for y² = f₀(x) over F = F_q,
-- q = 2h + 1, f₀ = X^(m₀+1) + Σ_{i ≤ m₀} g₀ i Xⁱ, m₀ = 2j, with c = (−1)^(m₀+1). They depend on F and f₀ only.
-- Stated without an extension field, so that counts over different extensions refer to the same term.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong)

module LinearAlgebra.FiniteFieldQuadraticSumSeries {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ q₀) (neg-F : (⊖ 𝟙) ≢ 𝟙)
  (m₀ : ℕ) (g₀ : ℕ → Fin (suc q₀)) (j : ℕ) (m₀≡ : m₀ ≡ j + j)
  where

import LinearAlgebra.FiniteFieldUnitsFin {suc q₀} isFieldF inverseF 1≢0F as UF
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (record { isCommutativeRing = isFieldF }))
  using () renaming (_^_ to _^F_)

open import Matrix.QuadraticLSeries isFieldF FinP._≟_ inverseF 1≢0F {suc q₀} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  {UF.units} UF.unitList h h>0 (UF.length-units-odd {h} (cong suc (sym odd-F))) neg-F m₀ g₀ ((⊖ 𝟙) ^F suc m₀) j m₀≡ public
  using (w; w-cong; w-one; w-*; Sdiv)
