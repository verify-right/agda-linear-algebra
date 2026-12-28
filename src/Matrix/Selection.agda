{-# OPTIONS --safe --without-K #-}
-- The matrix of a function between finite sets, and selection of rows and columns.
--
-- For f : Fin m → Fin n let rowsAt f be the m × n matrix with entry 1 at (i , f i), and colsAt f its transpose.
-- Multiplication by these matrices is composition with f:
--     rowsAt f · A ≋ A ∘ f      A · colsAt g ≋ (λ i j → A i (g j))      rowsAt f · A · colsAt g ≋ (λ i j → A (f i) (g j)).
-- Hence every statement about products (determinant, rank, divisibility of minors) applies to submatrices, to
-- permuted matrices and to matrices with repeated rows.
-- Over a commutative semiring rowsAt is functorial: it is `Matrix.Category.incidence`. An injective f gives rowsAt f · colsAt f ≋ I
-- (`rowsAt-colsAt`): for a permutation, the inverse of its matrix is the transpose.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4 (permutation matrices).
open import Algebra.Bundles using (Semiring)
module Matrix.Selection {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Matrix.Base R using (Matrix; _·_; _≋_; I; delta-left; delta-right; ·-cong; ≋-refl; ≋-trans)
open import Matrix.IdentityBlocks R using (I-same; I-off)

private
  variable m n m′ n′ : ℕ

-- Row i of rowsAt f is the basis row f i; column j of colsAt g is the basis column g j.
rowsAt : (Fin m → Fin n) → Matrix m n
rowsAt f i l = I (f i) l

colsAt : (Fin m → Fin n) → Matrix n m
colsAt g l j = I l (g j)

select-rows : ∀ (f : Fin m′ → Fin m) (A : Matrix m n) → rowsAt f · A ≋ A ∘ f
select-rows f A i j = delta-left (f i) (λ l → A l j)

select-cols : ∀ (A : Matrix m n) (g : Fin n′ → Fin n) → A · colsAt g ≋ (λ i j → A i (g j))
select-cols A g i j = delta-right (g j) (A i)

select : ∀ (f : Fin m′ → Fin m) (A : Matrix m n) (g : Fin n′ → Fin n) →
  (rowsAt f · A) · colsAt g ≋ (λ i j → A (f i) (g j))
select f A g = ≋-trans (·-cong (select-rows f A) ≋-refl) (select-cols (A ∘ f) g)

-- An injective function does not change the identity matrix.
I-injective : ∀ (f : Fin m → Fin n) → (∀ {i j} → f i ≡ f j → i ≡ j) → (λ i j → I (f i) (f j)) ≋ I
I-injective f inj i j = same (f i ≟ f j)
  where
  diagonal : ∀ {p} {a b : Fin p} → a ≡ b → I a b ≈ 1#
  diagonal {a = a} refl = I-same a

  same : Dec (f i ≡ f j) → I (f i) (f j) ≈ I i j
  same (yes e) = trans (diagonal e) (sym (diagonal (inj e)))
  same (no ne) = trans (I-off _ _ ne) (sym (I-off _ _ (ne ∘ cong f)))

rowsAt-colsAt : ∀ (f : Fin m → Fin n) → (∀ {i j} → f i ≡ f j → i ≡ j) → rowsAt f · colsAt f ≋ I
rowsAt-colsAt f inj = ≋-trans (select-rows f (colsAt f)) (I-injective f inj)
