{-# OPTIONS --safe --without-K #-}
-- Over ℤ/6 the matrix E = [3] is idempotent (3 · 3 = 9 = 3), but E does not split through any free module of
-- finite rank: no r, i : 1 × r, p : r × 1 satisfy p · i = I and i · p = E. The image of E is ℤ/2, a projective
-- but not free ℤ/6-module (it has 2 elements, not 6ᵏ). So the integer theorem
-- `Matrix.IdempotentSplittingInteger` does not extend to arbitrary commutative rings.
module Matrix.SplitIdempotentMod6 where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (zero)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeRing)
import Modular.Ring 4 as Z6
private R = Z6.commutativeRing
open import Matrix.Base (CommutativeRing.semiring R)
open import Matrix.SplitIdempotentRankOne R using (split-rank-one)
open CommutativeRing R using (_≈_; trans; sym; 0#; 1#)
open import Relation.Binary.PropositionalEquality using (refl)

E : Matrix 1 1
E _ _ = 3

E-idem : E · E ≋ E
E-idem zero zero = refl

private
  3≉0 : ¬ (3 ≈ 0#)
  3≉0 ()
  3≉1 : ¬ (3 ≈ 1#)
  3≉1 ()
  1≉0 : ¬ (1# ≈ 0#)
  1≉0 ()

-- E has no splitting through a free module of any finite rank r.
no-free-splitting : ∀ {r} (i : Matrix 1 r) (p : Matrix r 1) → p · i ≋ I → i · p ≋ E → ⊥
no-free-splitting i p pi ip with split-rank-one i p pi
... | inj₁ h = 3≉0 (trans {i = 3} {j = (i · p) zero zero} {k = 0#} (sym {x = (i · p) zero zero} {y = 3} (ip zero zero)) h)
... | inj₂ (inj₁ h) = 3≉1 (trans {i = 3} {j = (i · p) zero zero} {k = 1#} (sym {x = (i · p) zero zero} {y = 3} (ip zero zero)) h)
... | inj₂ (inj₂ h) = 1≉0 h
