{-# OPTIONS --safe --without-K #-}
-- Rank certificates across a cut ds | es of a tensor of shape ds ++ es.
-- `Factor r S` is a factorization S = Σ_{k<r} L_k ⊗ R_k, i.e. an
-- upper bound r on the flattening rank of S across the cut, stated
-- without reindexing the two sides to matrices.
-- `act-factor` proves monotonicity: a restriction that acts separately
-- on the two sides (`As ++ᴹ Bs`) maps a rank-r factorization to a
-- rank-r factorization.
-- Source: `Restricts.flattenMatrix_factor`, `Restricts.flatRank_le`
-- (asymptotic-tensor-rank-semicontinuity, MaxRankBound.lean); the
-- Lean statement flattens one leg, here the cut is any prefix of the legs.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.CutRank {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (_++_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Product R

record Factor {ds es} (r : ℕ) (S : Tensor (ds ++ es)) : Set (c ⊔ ℓ) where
  constructor factor
  field
    left   : Fin r → Tensor ds
    right  : Fin r → Tensor es
    equal  : S ≈ᵗ λ x → sum {r} (λ k → ⊗ {ds} {es} (left k) (right k) x)

open Factor public

record CutRestricts {ds es ds′ es′} (S : Tensor (ds ++ es)) (T : Tensor (ds′ ++ es′)) : Set (c ⊔ ℓ) where
  constructor cutRestricts
  field
    leftMaps  : Maps ds′ ds
    rightMaps : Maps es′ es
    witness   : act (leftMaps ++ᴹ rightMaps) S ≈ᵗ T

-- Monotonicity of the flattening-rank bound.
factor-mono : ∀ {ds es ds′ es′ r} {S : Tensor (ds ++ es)} {T : Tensor (ds′ ++ es′)} →
  CutRestricts S T → Factor r S → Factor r T
factor-mono {ds} {es} {ds′} {es′} {r} {S = S} {T = T} (cutRestricts As Bs w) (factor L Rt e) =
  factor (λ k → act As (L k)) (λ k → act Bs (Rt k)) λ x → begin
    T x ≈⟨ sym (w x) ⟩
    act (As ++ᴹ Bs) S x
      ≈⟨ act-cong {As = As ++ᴹ Bs} ≋ᵐ-refl e x ⟩
    act (As ++ᴹ Bs) (λ y → sum {r} (λ k → ⊗ {ds} {es} (L k) (Rt k) y)) x
      ≈⟨ act-sum (As ++ᴹ Bs) {r} (λ k → ⊗ {ds} {es} (L k) (Rt k)) x ⟩
    sum {r} (λ k → act (As ++ᴹ Bs) (⊗ {ds} {es} (L k) (Rt k)) x)
      ≈⟨ sum-cong-≋ {r} (λ k → act-⊗ As Bs (L k) (Rt k) x) ⟩
    sum {r} (λ k → ⊗ {ds′} {es′} (act As (L k)) (act Bs (Rt k)) x) ∎
