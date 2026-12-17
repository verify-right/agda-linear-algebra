{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.Frobenius {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Matrix.Kronecker R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)

-- Squared Frobenius norm for real scalars. No conjugation.
energy : ∀ {m n} → Matrix m n → Carrier
energy A = tr (A · A ᵀ)

energy-product : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) →
  energy (A ⊗ B) ≈ energy A * energy B
energy-product A B = trans
  (sum-cong-≋ (λ i → mixed-product A B (A ᵀ) (B ᵀ) i i))
  (trace (A · A ᵀ) (B · B ᵀ))

energy-power : ∀ {m n} (A : Matrix m n) k → energy (power k A) ≈ energy A ^ k
energy-power A zero = trans (+-identityʳ _) (trans (+-identityʳ _) (*-identityʳ _))
energy-power A (suc k) = trans (energy-product A (power k A)) (*-cong refl (energy-power A k))
