{-# OPTIONS --safe --without-K #-}
-- Minors of a Kronecker product along product index maps.
--
-- As in `Matrix.MinorSelection`, a minor of A : m × n is selected by index maps i : Fin r → Fin m (rows) and
-- j : Fin s → Fin n (columns); it is the matrix λ a b → A (i a) (j b). The maps need not be injective or monotone.
-- Rows of A ⊗ B are indexed by Fin (m * p) ≅ Fin m × Fin p through `combine`/`remQuot` (`Matrix.Kronecker`), so two
-- index maps i : Fin r → Fin m and k : Fin r′ → Fin p give a product index map i ⊠ k : Fin (r * r′) → Fin (m * p),
--     (i ⊠ k) (combine a c) ≡ combine (i a) (k c)                                          (`⊠-combine`).
-- Results:
--   * the (i ⊠ k, j ⊠ l) minor of A ⊗ B is the Kronecker product of the (i, j) minor of A and the (k, l) minor of B,
--     entrywise up to propositional equality                                                 (`minor-⊗`);
--   * i ⊠ k is injective when i and k are                                                    (`⊠-injective`);
--   * for an r × r minor of A and an s × s minor of B,
--     det (the (i ⊠ k, j ⊠ l) minor of A ⊗ B) ≈ det (A-minor) ^ s · det (B-minor) ^ r       (`det-minor-⊗`);
--     A and B may be rectangular.
-- `minor-⊗` holds because both sides have the entry A (i a) (j b) · B (k c) (l d) at the row (a , c) and column
-- (b , d): it is `Matrix.Kronecker.entry` read at the selected indices. `det-minor-⊗` is `minor-⊗` followed by
-- `Matrix.KroneckerDeterminant.det-⊗`.
-- Provenance: direct port of Mathlib `Matrix.kroneckerMap_submatrix_submatrix`
--   (Mathlib/LinearAlgebra/Matrix/Kronecker.lean), specialized to Fin indices with the product index encoded by
--   `combine`; there the statement holds by `rfl` because the product index type is a Cartesian product.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.KroneckerMinor {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (_≈_; _*_; reflexive; trans)
import Data.Nat.Base as ℕ
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (combine-injective; combine-remQuot; remQuot-combine)
open import Data.Product.Base using (proj₁; proj₂; uncurry)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring R) using (_^_)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (_⊗_; entry)
open import Matrix.Determinant R using (det; det-cong)
open import Matrix.KroneckerDeterminant R using (det-⊗)

infixl 8 _⊠_

-- The product index map: act by i on the first coordinate and by k on the second.
_⊠_ : ∀ {r r′ m p} → (Fin r → Fin m) → (Fin r′ → Fin p) → Fin (r ℕ.* r′) → Fin (m ℕ.* p)
(_⊠_ {r} {r′} i k) x = uncurry (λ a c → combine (i a) (k c)) (remQuot {r} r′ x)

⊠-combine : ∀ {r r′ m p} (i : Fin r → Fin m) (k : Fin r′ → Fin p) (a : Fin r) (c : Fin r′) →
  (i ⊠ k) (combine a c) P.≡ combine (i a) (k c)
⊠-combine {r′ = r′} i k a c = P.cong (uncurry (λ a c → combine (i a) (k c))) (remQuot-combine {k = r′} a c)

-- Selecting product coordinates of A ⊗ B is the Kronecker product of the selected minors.
minor-⊗ : ∀ {m n p q r s r′ s′} (A : Matrix m n) (B : Matrix p q)
  (i : Fin r → Fin m) (j : Fin s → Fin n) (k : Fin r′ → Fin p) (l : Fin s′ → Fin q) (x : Fin (r ℕ.* r′)) (y : Fin (s ℕ.* s′)) →
  (A ⊗ B) ((i ⊠ k) x) ((j ⊠ l) y) P.≡ ((λ a b → A (i a) (j b)) ⊗ (λ c d → B (k c) (l d))) x y
minor-⊗ A B i j k l x y = entry A B _ _ _ _

⊠-injective : ∀ {r r′ m p} (i : Fin r → Fin m) (k : Fin r′ → Fin p) →
  (∀ {a b} → i a P.≡ i b → a P.≡ b) → (∀ {a b} → k a P.≡ k b → a P.≡ b) →
  ∀ {x y} → (i ⊠ k) x P.≡ (i ⊠ k) y → x P.≡ y
⊠-injective {r} {r′} i k inj-i inj-k {x} {y} eq =
  P.trans (P.sym (combine-remQuot {r} r′ x))
    (P.trans (P.cong₂ combine (inj-i (proj₁ same)) (inj-k (proj₂ same))) (combine-remQuot {r} r′ y))
  where
  same = combine-injective (i (proj₁ (remQuot {r} r′ x))) (k (proj₂ (remQuot {r} r′ x)))
                           (i (proj₁ (remQuot {r} r′ y))) (k (proj₂ (remQuot {r} r′ y))) eq

-- The determinant of a square product minor.
det-minor-⊗ : ∀ {m m′ n n′ r s} (A : Matrix m m′) (B : Matrix n n′)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) (k : Fin s → Fin n) (l : Fin s → Fin n′) →
  det (λ x y → (A ⊗ B) ((i ⊠ k) x) ((j ⊠ l) y)) ≈
    det (λ a b → A (i a) (j b)) ^ s * det (λ c d → B (k c) (l d)) ^ r
det-minor-⊗ A B i j k l = trans (det-cong (λ x y → reflexive (minor-⊗ A B i j k l x y)))
  (det-⊗ (λ a b → A (i a) (j b)) (λ c d → B (k c) (l d)))
