{-# OPTIONS --safe --without-K #-}
-- Witness-carrying tensor restriction S ≥ T: a family of matrices As with
-- act As S ≈ T. Restriction is reflexive and transitive, and invariant
-- under equality of tensors; the witnesses compose by `_⊙_`.
-- Source: `Restricts`, `Restricts.refl`, `Restricts.trans` in
-- asymptotic-tensor-rank-semicontinuity (MaxRankBound.lean), for the
-- Cartesian fragment of list-shaped tensors.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Restriction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Level using (_⊔_)
open import Data.Product.Base using (Σ; _,_)
open import Tensor.Finite R

record Restricts {ds es} (S : Tensor ds) (T : Tensor es) : Set (c ⊔ ℓ) where
  constructor restricts
  field
    maps    : Maps es ds
    witness : act maps S ≈ᵗ T

open Restricts public

restricts-refl : ∀ {ds} (T : Tensor ds) → Restricts T T
restricts-refl {ds} T = restricts (idMaps ds) (act-id ds T)

restricts-trans : ∀ {ds es fs} {S : Tensor ds} {T : Tensor es} {U : Tensor fs} →
  Restricts S T → Restricts T U → Restricts S U
restricts-trans {S = S} (restricts As p) (restricts Bs q) =
  restricts (Bs ⊙ As) λ i →
    trans (act-comp Bs As S i) (trans (act-cong {As = Bs} ≋ᵐ-refl p i) (q i))

-- Restriction respects equality of tensors on both sides.
restricts-congʳ : ∀ {ds es} {S : Tensor ds} {T T′ : Tensor es} →
  T ≈ᵗ T′ → Restricts S T → Restricts S T′
restricts-congʳ e (restricts As p) = restricts As (λ i → trans (p i) (e i))

restricts-congˡ : ∀ {ds es} {S S′ : Tensor ds} {T : Tensor es} →
  S ≈ᵗ S′ → Restricts S T → Restricts S′ T
restricts-congˡ {ds} e (restricts As p) =
  restricts As (λ i → trans (act-cong {As = As} ≋ᵐ-refl (λ k → sym (e k)) i) (p i))
