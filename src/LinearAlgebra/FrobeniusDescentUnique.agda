{-# OPTIONS --safe --without-K #-}
-- Uniqueness of coefficients in Frobenius descent: the F_A-fixed basis is K-linearly independent.
--
-- If det C ≠ 0, the columns of C are K-linearly independent (`columns-independent`), and so are its rows
-- (`rows-independent`).  Proof: a right inverse N of C (`LinearAlgebra.RankMinors.right-inverse`) gives
-- u = u·(C·N) = (u·C)·N, so u·C = 0 forces u = 0; the column case applies this to Cᵀ (`det-transpose`).
-- With `LinearAlgebra.FrobeniusDescentCocycleExact.descent` (spanning) this gives the isomorphism
-- Kⁿ ≅ K ⊗_{Fix F_A} Fix(F_A): every vector has exactly one expression Σⱼ aⱼ·(column j of C).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. VI, Thm. 10.1 (the n-dimensional case of Hilbert 90).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescentUnique {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; Matrix; dot)
open CommutativeRing Field using (0#; _*_; zeroˡ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import Matrix.Determinant Field using (det)
open import Matrix.Determinant.Transpose Field using (det-transpose)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankMinors isField inverse nontrivial using (right-inverse)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-col; _ᵀ; dot-sym)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)

private
  dot-zero : ∀ {n} (r x : Row n) → (∀ i → r i ≡ 0#) → dot r x ≡ 0#
  dot-zero {n} r x z = trans (sum-cong-≋ {n} (λ j → trans (cong (λ t → t * x j) (z j)) (zeroˡ (x j)))) (zeros n)

  dot-congʳ : ∀ {n} (r x y : Row n) → (∀ j → x j ≡ y j) → dot r x ≡ dot r y
  dot-congʳ {n} r x y e = sum-cong-≋ {n} (λ j → cong (r j *_) (e j))

-- u·C = 0 ⇒ u = 0.
rows-independent : ∀ {n} (C : Matrix n n) → det C ≢ 0# → ∀ (u : Row n) →
  (∀ m → dot u (λ i → C i m) ≡ 0#) → ∀ l → u l ≡ 0#
rows-independent C nz u h l =
  trans (sym (dot-col u l))
    (trans (dot-congʳ u _ _ (λ j → sym (CN j l))) (trans (dot-dot u C (λ j → N j l)) (dot-zero _ _ h)))
  where N = proj₁ (right-inverse C nz)
        CN = proj₂ (right-inverse C nz)

-- C·a = 0 ⇒ a = 0: the columns of C are K-linearly independent.
columns-independent : ∀ {n} (C : Matrix n n) → det C ≢ 0# → ∀ (a : Row n) →
  (∀ i → dot (C i) a ≡ 0#) → ∀ m → a m ≡ 0#
columns-independent C nz a h =
  rows-independent (C ᵀ) (λ d → nz (trans (sym (det-transpose C)) d)) a (λ i → trans (dot-sym a (C i)) (h i))
