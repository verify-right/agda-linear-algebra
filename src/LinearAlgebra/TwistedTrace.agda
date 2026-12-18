{-# OPTIONS --safe --without-K #-}
-- Twisted traces. For an additive endomorphism θ of an abelian group with θ^f = id,
--   tr_f(w) = w + θw + ⋯ + θ^(f−1) w
-- is θ-fixed (`trace-fixed`). The proof telescopes, tr_{f+1}(w) = w + tr_f(θw) = tr_f(w) + θ^f w,
-- and never divides by f. This is the descent step T_c(y) = ∑_{i<f} θ^i(cy) of Galois
-- descent for a semilinear θ with θ^f = id; see Serre, Local Fields, Ch. VII §5.
--
-- Migrated from agda-tensor-geometry's Algebra.TwistedTrace (no change to the proofs):
-- the module is generic over any abelian group and belongs with the other cyclic-trace
-- machinery (LinearAlgebra.CyclicTrace, LinearAlgebra.FiniteTrace) in this library. See
-- ATG-DESCENT-HANDOFF.md in agda-tensor-geometry for the coordination note.
open import Algebra.Bundles using (AbelianGroup)
module LinearAlgebra.TwistedTrace {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.Reasoning.Setoid setoid

module _ (θ : A → A) (θ-cong : ∀ {x y} → x ≈ y → θ x ≈ θ y)
  (θ-∙ : ∀ x y → θ (x ∙ y) ≈ θ x ∙ θ y) (θ-ε : θ ε ≈ ε) where

  pow : ℕ → A → A
  pow zero w = w
  pow (suc k) w = θ (pow k w)

  tr : ℕ → A → A
  tr zero w = ε
  tr (suc f) w = w ∙ tr f (θ w)

  tr-cong : ∀ f {x y} → x ≈ y → tr f x ≈ tr f y
  tr-cong zero e = refl
  tr-cong (suc f) e = ∙-cong e (tr-cong f (θ-cong e))

  -- θ commutes with the trace.
  θ-tr : ∀ f w → θ (tr f w) ≈ tr f (θ w)
  θ-tr zero w = θ-ε
  θ-tr (suc f) w = trans (θ-∙ w (tr f (θ w))) (∙-congˡ (θ-tr f (θ w)))

  pow-suc : ∀ k w → pow k (θ w) ≈ pow (suc k) w
  pow-suc zero w = refl
  pow-suc (suc k) w = θ-cong (pow-suc k w)

  -- The other end of the telescope: tr_{f+1}(w) = tr_f(w) + θ^f w.
  tr-end : ∀ f w → tr (suc f) w ≈ tr f w ∙ pow f w
  tr-end zero w = trans (identityʳ w) (sym (identityˡ w))
  tr-end (suc f) w = begin
    w ∙ tr (suc f) (θ w)              ≈⟨ ∙-congˡ (tr-end f (θ w)) ⟩
    w ∙ (tr f (θ w) ∙ pow f (θ w))    ≈⟨ sym (assoc _ _ _) ⟩
    (w ∙ tr f (θ w)) ∙ pow f (θ w)    ≈⟨ ∙-congˡ (pow-suc f w) ⟩
    (w ∙ tr f (θ w)) ∙ pow (suc f) w  ∎

  trace-fixed : ∀ f w → pow f w ≈ w → θ (tr f w) ≈ tr f w
  trace-fixed f w period = trans (θ-tr f w) (cancelʳ (begin
    tr f (θ w) ∙ w      ≈⟨ comm _ _ ⟩
    w ∙ tr f (θ w)      ≈⟨ tr-end f w ⟩
    tr f w ∙ pow f w    ≈⟨ ∙-congˡ period ⟩
    tr f w ∙ w          ∎))
    where
    cancelʳ : ∀ {x y z} → x ∙ z ≈ y ∙ z → x ≈ y
    cancelʳ {x} {y} {z} e = begin
      x                  ≈⟨ sym (identityʳ x) ⟩
      x ∙ ε              ≈⟨ ∙-congˡ (sym (inverseʳ z)) ⟩
      x ∙ (z ∙ z ⁻¹)     ≈⟨ sym (assoc _ _ _) ⟩
      (x ∙ z) ∙ z ⁻¹     ≈⟨ ∙-congʳ e ⟩
      (y ∙ z) ∙ z ⁻¹     ≈⟨ assoc _ _ _ ⟩
      y ∙ (z ∙ z ⁻¹)     ≈⟨ ∙-congˡ (inverseʳ z) ⟩
      y ∙ ε              ≈⟨ identityʳ y ⟩
      y                  ∎
