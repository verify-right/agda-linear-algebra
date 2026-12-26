{-# OPTIONS --safe --without-K #-}
-- Transposition reverses products: (A·B)ᵀ = Bᵀ·Aᵀ over a commutative semiring.
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.Transpose {r ℓ} (R : CommutativeSemiring r ℓ) where

open CommutativeSemiring R using (semiring; *-comm)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; _ᵀ; sum-cong-≋)

·-transpose : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) → (A · B) ᵀ ≋ B ᵀ · A ᵀ
·-transpose {n = n} A B i j = sum-cong-≋ {n} (λ k → *-comm (A j k) (B k i))
