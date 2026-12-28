{-# OPTIONS --safe --without-K #-}
-- Entrywise addition of matrices over a semiring.
--
-- Matrices of one shape form a commutative monoid under `_⊞_`, and the matrix product distributes over it on
-- both sides (`·-distribˡ-⊞`, `·-distribʳ-⊞`). Negation over a ring is in `Matrix.Negation`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII §1.
open import Algebra.Bundles using (Semiring)
module Matrix.Addition {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (_+_; _*_; 0#; trans; +-cong; +-assoc; +-comm; distribˡ; distribʳ; zeroˡ)
open import Matrix.Base R using (Matrix; _·_; _≋_; sum-cong-≋; sum-zero)
open import Algebra.Properties.CommutativeMonoid.Sum (Semiring.+-commutativeMonoid R) using (∑-distrib-+)
open import Data.Fin.Base using (Fin)

infixl 6 _⊞_
_⊞_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(A ⊞ B) i j = A i j + B i j

⊞-cong : ∀ {m n} {A A′ B B′ : Matrix m n} → A ≋ A′ → B ≋ B′ → A ⊞ B ≋ A′ ⊞ B′
⊞-cong e f i j = +-cong (e i j) (f i j)

⊞-assoc : ∀ {m n} (A B C : Matrix m n) → (A ⊞ B) ⊞ C ≋ A ⊞ (B ⊞ C)
⊞-assoc A B C i j = +-assoc _ _ _

⊞-comm : ∀ {m n} (A B : Matrix m n) → A ⊞ B ≋ B ⊞ A
⊞-comm A B i j = +-comm _ _

·-distribʳ-⊞ : ∀ {m k n} (A B : Matrix m k) (C : Matrix k n) → (A ⊞ B) · C ≋ (A · C) ⊞ (B · C)
·-distribʳ-⊞ {k = k} A B C i j = trans (sum-cong-≋ {k} (λ l → distribʳ (C l j) (A i l) (B i l))) (∑-distrib-+ (λ l → A i l * C l j) (λ l → B i l * C l j))

·-distribˡ-⊞ : ∀ {m k n} (A : Matrix m k) (B C : Matrix k n) → A · (B ⊞ C) ≋ (A · B) ⊞ (A · C)
·-distribˡ-⊞ {k = k} A B C i j = trans (sum-cong-≋ {k} (λ l → distribˡ (A i l) (B l j) (C l j))) (∑-distrib-+ (λ l → A i l * B l j) (λ l → A i l * C l j))

zero-· : ∀ {m k n} (B : Matrix k n) → ((λ (_ : Fin m) (_ : Fin k) → 0#) · B) ≋ (λ _ _ → 0#)
zero-· {k = k} B i j = trans (sum-cong-≋ {k} (λ l → zeroˡ _)) (sum-zero k)
