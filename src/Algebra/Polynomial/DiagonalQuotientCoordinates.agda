{-# OPTIONS --safe --without-K #-}
-- Coordinates on K[X]^m modulo a diagonal matrix.
--
-- Congruence modulo diag(d₀, …, d_{m−1}) is componentwise (`Matrix.QuotientDiagonal`), so
--   K[X]^m / diag(d)·K[X]^m ≅ K[X]/(d₀) ⊕ … ⊕ K[X]/(d_{m−1}).
-- `columns` concatenates coordinate systems of the summands: if K[X]/(dᵢ) ≅ K^{ℓᵢ}, the quotient is K^{ℓ₀ + … + ℓ_{m−1}}.
-- This is `Algebra.DiagonalCoordinates` for R = K[X] and relᵢ = congruence modulo dᵢ.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7; S. Lang, Linear Algebra, 3rd ed., Ch. V §3.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.Polynomial.DiagonalQuotientCoordinates {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Level using (_⊔_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.Core using (Rel)
open import Polynomial.ListRing K
open import Algebra.Polynomial.QuotientCoordinates K zero? inv nz1 using (Mod) renaming (Sys to Sys₁)
open import Matrix.QuotientRelation polyRing using (Col)
import Algebra.DiagonalCoordinates K zero? inv nz1 polyRing _·_ ≈-refl as DC
open DC public using (_⋆_; SysC; relabelC; pullbackC; total)

-- Componentwise congruence: vᵢ ≡ wᵢ mod dᵢ.
Diag : ∀ {m} → (Fin m → Poly) → Col m → Col m → Set (c ⊔ ℓ)
Diag d = DC.Along (λ i → Mod (d i))

-- The direct sum of coordinate systems of the summands.
columns : ∀ {m} (d : Fin m → Poly) (len : Fin m → ℕ) → (∀ i → Sys₁ (Mod (d i)) (len i)) → SysC m (Diag d) (total len)
columns d = DC.columns (λ i → Mod (d i))
