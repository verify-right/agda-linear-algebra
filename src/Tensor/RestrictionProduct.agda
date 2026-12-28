{-# OPTIONS --safe --without-K #-}

-- Operations with two arguments preserve restriction if they commute with `act`:
--   act (G As Bs) (τ S T) ≈ τ′ (act As S) (act Bs T)
-- gives S ≥ S′ and T ≥ T′ ⟹ τ S T ≥ τ′ S′ T′ (`restricts-map₂`). The Kronecker
-- product, the direct sum and the product of shapes are such operations.
open import Algebra.Bundles using (CommutativeSemiring)

module Tensor.RestrictionProduct {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (trans)
open import Data.Unit.Base using (⊤; tt)
open import Shape.ElementsProduct using (element-map₂)
open import Tensor.Finite R
open import Tensor.Restriction R
open import Tensor.RestrictionCategory R using (toArrow; fromArrow)

restricts-map₂ : ∀ {ds es ds′ es′ ds″ es″} (G : Maps es ds → Maps es′ ds′ → Maps es″ ds″)
  (τ : Tensor ds → Tensor ds′ → Tensor ds″) (τ′ : Tensor es → Tensor es′ → Tensor es″) →
  (∀ {U U′ V V′} → U ≈ᵗ U′ → V ≈ᵗ V′ → τ′ U V ≈ᵗ τ′ U′ V′) →
  (∀ As Bs S T → act (G As Bs) (τ S T) ≈ᵗ τ′ (act As S) (act Bs T)) →
  ∀ {S S′ T T′} → Restricts S S′ → Restricts T T′ → Restricts (τ S T) (τ′ S′ T′)
restricts-map₂ G τ τ′ cong natural r s = fromArrow
  (element-map₂ {Hom = Maps} {Tensor} {_≈ᵗ_} {act} {λ _ → ⊤} {Hom′ = Maps} {Tensor} {_≈ᵗ_} {act} {λ _ → ⊤}
    {Hom″ = Maps} {Tensor} {_≈ᵗ_} {act} {λ _ → ⊤}
    (λ e e′ i → trans (e i) (e′ i)) G (λ _ _ → tt) τ′ τ cong natural (toArrow r) (toArrow s))
