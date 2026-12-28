{-# OPTIONS --safe --without-K #-}
-- BC-8: `Matrix.GramPositive` for ℤ and ℚ.
-- For B : n × r over ℤ or ℚ with a nonzero r × r minor (full column rank):
--   det(BᵀB) ≥ 0, det(BᵀB) ≠ 0, and `Cancel (det BᵀB)` holds, so `Matrix.GramProjector`
--   gives Qᵀ = Q and Q·B = det(BᵀB) B for Q = B adj(BᵀB) Bᵀ: apply `Matrix.GramProjector.projector-sym`
--   and `projector-B` to `ℤ-gram.gram-det-cancel B p ne` (resp. `ℚ-gram.gram-det-cancel`).
module Matrix.GramPositiveInstances where

open import Data.Integer.Base as ℤ using (ℤ; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Level using (0ℓ)
open import Matrix.GramPositive using (SquareOrder)
import Matrix.GramPositive ZP.+-*-commutativeRing as GZ
import Matrix.GramPositive QP.+-*-commutativeRing as GQ

open import Arithmetic.IntegerRational using (square-nonneg)
import Algebra.RationalOrder as RO

------------------------------------------------------------------------
-- ℤ

ℤ-order : SquareOrder ZP.+-*-commutativeRing 0ℓ
ℤ-order = record
  { Nn = 0ℤ ℤ.≤_
  ; Nn-cong = λ { refl h → h }
  ; nn-0 = ZP.≤-refl
  ; nn-+ = λ {x} {y} hx hy → ZP.+-mono-≤ hx hy
  ; nn-square = square-nonneg
  ; nn-+-zero = λ {x} {y} hx hy e → ZP.≤-antisym
      (ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityʳ x))) (ZP.≤-trans (ZP.+-monoʳ-≤ x hy) (ZP.≤-reflexive e))) hx
  ; no-zero-divisors = λ {x} {y} e → ZP.i*j≡0⇒i≡0∨j≡0 x e
  }

module ℤ-gram = GZ.Positivity ℤ-order

------------------------------------------------------------------------
-- ℚ

ℚ-order : SquareOrder QP.+-*-commutativeRing 0ℓ
ℚ-order = record
  { Nn = 0ℚ ℚ.≤_
  ; Nn-cong = λ { refl h → h }
  ; nn-0 = QP.≤-refl
  ; nn-+ = λ {x} {y} hx hy → QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ 0ℚ))) (QP.+-mono-≤ hx hy)
  ; nn-square = RO.square-nonneg
  ; nn-+-zero = λ {x} {y} hx hy e → QP.≤-antisym
      (QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ x))) (QP.≤-trans (QP.+-monoʳ-≤ x hy) (QP.≤-reflexive e))) hx
  ; no-zero-divisors = QP.p*q≡0⇒p≡0∨q≡0
  }

module ℚ-gram = GQ.Positivity ℚ-order
