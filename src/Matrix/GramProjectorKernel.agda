{-# OPTIONS --safe --without-K #-}
-- BC-8: Q = B adj(BᵀB) Bᵀ acts as d = det(BᵀB) on col(B) and, when col(B) is the kernel of A,
-- is a projector onto ker A, without rank machinery.
--   projector-colspace : Q·(B·y) ≋ d ⋆ (B·y)                        (needs Cancel d)
--   kernel-projector   : if A·B ≋ O and every x with A·x ≋ O is B·y, then
--                          (i)  A·Q ≋ O          (col Q ⊆ ker A)
--                          (ii) A·x ≋ O → Q·x ≋ d ⋆ x   (Q = d on ker A).
-- Over a field with d ≠ 0, Q/d is idempotent with image ker A (by (i), (ii)), so
-- rank Q = dim ker A = nullity A = r when B has full column rank. A `Matrix.RankDefect` statement
-- is not made here.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.GramProjectorKernel {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Matrix.Base semiring
open import Matrix.GramProjector R

private
  variable m n r k : ℕ

-- Every solution of A·x = 0 (x a column) is a combination B·y of the columns of B.
Spans-kernel : Matrix m n → Matrix n r → Set (c ⊔ ℓ)
Spans-kernel {n = n} {r = r} A B = ∀ (x : Matrix n 1) → A · x ≋ O → Σ (Matrix r 1) λ y → B · y ≋ x

projector-colspace : (B : Matrix n r) → Cancel (gram-det B) → (y : Matrix r k) →
  projector B · (B · y) ≋ gram-det B ⋆ (B · y)
projector-colspace B can y = ≋-trans (≋-sym (·-assoc (projector B) B y))
  (≋-trans (·-cong {B = y} (projector-B B can) ≋-refl) (·-⋆ʳ (gram-det B) B y))

kernel-projector : (A : Matrix m n) (B : Matrix n r) → Cancel (gram-det B) → A · B ≋ O → Spans-kernel A B →
  (A · projector B ≋ O) × (∀ (x : Matrix n 1) → A · x ≋ O → projector B · x ≋ gram-det B ⋆ x)
kernel-projector A B can AB span = projector-kernel A B AB , λ x Ax → kernel-fixed x (span x Ax)
  where
  kernel-fixed : ∀ (x : Matrix _ 1) → Σ (Matrix _ 1) (λ y → B · y ≋ x) → projector B · x ≋ gram-det B ⋆ x
  kernel-fixed x (y , By) = ≋-trans (·-cong {A = projector B} ≋-refl (≋-sym By))
    (≋-trans (projector-colspace B can y) (⋆-cong refl By))
