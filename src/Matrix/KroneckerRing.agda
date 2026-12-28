{-# OPTIONS --safe --without-K #-}
-- Additivity of the Kronecker product over a commutative ring (complements `Matrix.Kronecker` of
-- agda-linear-algebra): sums, negation and zero in either factor (`⊗-+ˡ`, `⊗-+ʳ`, `⊗-negˡ`, `⊗-negʳ`, `⊗-0ˡ`, `⊗-0ʳ`).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.KroneckerRing {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿distribʳ-*)
open import Data.Nat.Base as ℕ using (ℕ)
open import Matrix.Base semiring using (Matrix; _≋_)
open import Matrix.Kronecker commutativeSemiring using (_⊗_)
open import Matrix.Addition semiring public using (_⊞_)
open import Matrix.Negation ring public using () renaming (negM to ⊟_)

module _ {m n p q : ℕ} where
  ⊗-+ˡ : (A B : Matrix m n) (C : Matrix p q) → ((A ⊞ B) ⊗ C) ≋ ((A ⊗ C) ⊞ (B ⊗ C))
  ⊗-+ˡ A B C x y = distribʳ _ _ _

  ⊗-+ʳ : (A : Matrix m n) (B C : Matrix p q) → (A ⊗ (B ⊞ C)) ≋ ((A ⊗ B) ⊞ (A ⊗ C))
  ⊗-+ʳ A B C x y = distribˡ _ _ _

  ⊗-negˡ : (A : Matrix m n) (C : Matrix p q) → ((⊟ A) ⊗ C) ≋ (⊟ (A ⊗ C))
  ⊗-negˡ A C x y = sym (-‿distribˡ-* _ _)

  ⊗-negʳ : (A : Matrix m n) (C : Matrix p q) → (A ⊗ (⊟ C)) ≋ (⊟ (A ⊗ C))
  ⊗-negʳ A C x y = sym (-‿distribʳ-* _ _)

  ⊗-0ˡ : (C : Matrix p q) → (_⊗_ {m} {n} (λ _ _ → 0#) C) ≋ (λ _ _ → 0#)
  ⊗-0ˡ C x y = zeroˡ _

  ⊗-0ʳ : (A : Matrix m n) → (_⊗_ {p = p} {q = q} A (λ _ _ → 0#)) ≋ (λ _ _ → 0#)
  ⊗-0ʳ A x y = zeroʳ _
