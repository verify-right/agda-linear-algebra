{-# OPTIONS --safe --without-K #-}
-- Entrywise negation of matrices over a ring.
--
-- `negM A` is the inverse of A for the addition of `Matrix.Addition`, and negation passes through the matrix
-- product: (−A)·B = −(A·B) = A·(−B) (`negM-·ˡ`, `negM-·ʳ`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII §1.
open import Algebra.Bundles using (Ring)
module Matrix.Negation {c ℓ} (R : Ring c ℓ) where

open Ring R using (-_; 0#; semiring; refl; sym; trans; *-cong; zeroʳ; -‿inverseˡ; -‿inverseʳ)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; sum-cong-≋; sum-zero)
open import Matrix.Addition semiring using (_⊞_; ·-distribˡ-⊞; ·-distribʳ-⊞; zero-·)
open import Algebra.Properties.Group (Ring.+-group R) using (inverseˡ-unique)

negM : ∀ {m n} → Matrix m n → Matrix m n
negM A i j = - A i j

-- A + (−A) = 0.
⊞-neg : ∀ {m n} (A : Matrix m n) → A ⊞ negM A ≋ (λ _ _ → 0#)
⊞-neg A i j = -‿inverseʳ (A i j)

negM-·ˡ : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → (negM A · B) ≋ negM (A · B)
negM-·ˡ A B i j = inverseˡ-unique _ _ (trans (sym (·-distribʳ-⊞ (negM A) A B i j))
  (trans (sum-cong-≋ (λ l → *-cong (-‿inverseˡ (A i l)) refl)) (zero-· B i j)))

negM-·ʳ : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → (A · negM B) ≋ negM (A · B)
negM-·ʳ {k = k} A B i j = inverseˡ-unique _ _ (trans (sym (·-distribˡ-⊞ A (negM B) B i j))
  (trans (sum-cong-≋ (λ l → *-cong refl (-‿inverseˡ (B l j))))
    (trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k))))
