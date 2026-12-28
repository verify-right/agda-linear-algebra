{-# OPTIONS --safe --without-K #-}
-- A 1 × 1 idempotent [e] over a commutative ring that splits through a free module Rʳ has e = 0 or e = 1,
-- unless the ring is trivial. Hence idempotent matrices over a ring need not split through free modules:
-- over ℤ/6, multiplication by 3 is idempotent (3 · 3 = 9 = 3) with image ℤ/2, a projective module that is not free.
--
-- If i : 1 × r and p : r × 1 satisfy p · i = I then:
--   r = 0: i · p = 0;   r = 1: i · p = p₀ i₀ = 1;   r ≥ 2: i₁ = i₁ (p₀ i₀) = (p₀ i₁) i₀ = 0, so 1 = p₁ i₁ = 0.
-- This is the elementary counterpart of "a free module over a ring with only trivial idempotents is
-- indecomposable": it shows that the integer theorem `Matrix.IdempotentSplittingInteger` needs the Smith form.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SplitIdempotentRankOne {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Binary.Reasoning.Setoid setoid as Eq
open import Matrix.Base semiring

-- An idempotent [e] that splits through Rʳ is 0 or 1, or the ring is trivial.
split-rank-one : ∀ {r} (i : Matrix 1 r) (p : Matrix r 1) → p · i ≋ I →
  (i · p) zero zero ≈ 0# ⊎ ((i · p) zero zero ≈ 1# ⊎ 1# ≈ 0#)
split-rank-one {zero} i p pi = inj₁ refl
split-rank-one {suc zero} i p pi = inj₂ (inj₁ e)
  where
  open Eq
  e : (i · p) zero zero ≈ 1#
  e = begin
    i zero zero * p zero zero + 0#  ≈⟨ +-identityʳ _ ⟩
    i zero zero * p zero zero       ≈⟨ *-comm _ _ ⟩
    p zero zero * i zero zero       ≈⟨ sym (+-identityʳ _) ⟩
    p zero zero * i zero zero + 0#  ≈⟨ pi zero zero ⟩
    1#                              ∎
split-rank-one {suc (suc r)} i p pi = inj₂ (inj₂ e)
  where
  open Eq
  p0i0 : p zero zero * i zero zero ≈ 1#
  p0i0 = trans (sym (+-identityʳ _)) (pi zero zero)
  p0i1 : p zero zero * i zero (suc zero) ≈ 0#
  p0i1 = trans (sym (+-identityʳ _)) (pi zero (suc zero))
  p1i1 : p (suc zero) zero * i zero (suc zero) ≈ 1#
  p1i1 = trans (sym (+-identityʳ _)) (pi (suc zero) (suc zero))
  i1≈0 : i zero (suc zero) ≈ 0#
  i1≈0 = begin
    i zero (suc zero)                                         ≈⟨ sym (*-identityʳ _) ⟩
    i zero (suc zero) * 1#                                    ≈⟨ *-cong refl (sym p0i0) ⟩
    i zero (suc zero) * (p zero zero * i zero zero)           ≈⟨ sym (*-assoc _ _ _) ⟩
    (i zero (suc zero) * p zero zero) * i zero zero           ≈⟨ *-cong (*-comm _ _) refl ⟩
    (p zero zero * i zero (suc zero)) * i zero zero           ≈⟨ *-cong p0i1 refl ⟩
    0# * i zero zero                                          ≈⟨ zeroˡ _ ⟩
    0#                                                        ∎
  e : 1# ≈ 0#
  e = begin
    1#                                         ≈⟨ sym p1i1 ⟩
    p (suc zero) zero * i zero (suc zero)      ≈⟨ *-cong refl i1≈0 ⟩
    p (suc zero) zero * 0#                     ≈⟨ zeroʳ _ ⟩
    0#                                         ∎
