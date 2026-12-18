{-# OPTIONS --safe --without-K #-}
-- Intersection dimensions over a finite field in terms of the computed rank.
--
-- `Matrix.IntersectionSemicontinuity` states "dim(col A ∩ col B) ≥ k" as the absence of a nonzero minor of size
-- p + q − k + 1 of [A | B] (`IntDim≥`). Over a finite field the determinantal rank is the computed rank
-- (`LinearAlgebra.MinorRank`), so the statement is equivalent to rank [A | B] ≤ p + q − k (`intdim⇔rank`).
-- For A, B of full column rank, dim(col A ∩ col B) = p + q − rank [A | B] (not proved here).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.IntersectionRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_; _∸_; suc; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (splitAt)
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using ([_,_]′)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.MinorRank isField inverse nontrivial using (rank≥⇒minor; minor⇒rank≥)
open import Matrix.Determinant Field using (det)
open CommutativeRing Field using (0#)

-- Column concatenation [A | B].
cat : ∀ {n p r} → Matrix n p → Matrix n r → Matrix n (p + r)
cat A B i k = [ A i , B i ]′ (splitAt _ k)

-- Some s × s minor is nonzero.
Rk : ∀ {m n} → ℕ → Matrix m n → Set
Rk {m} {n} s M = Σ (Fin s → Fin m) λ i → Σ (Fin s → Fin n) λ j → det (λ a b → M (i a) (j b)) ≢ 0#

Rk⇔rank : ∀ {m n} s (M : Matrix m n) → Rk s M ⇔ s ≤ Solve.rank M
Rk⇔rank s M = mk⇔ (λ { (i , j , nz) → minor⇒rank≥ s M i j nz }) (rank≥⇒minor s M)

-- dim(col A ∩ col B) ≥ k as the absence of a nonzero minor of size p + q − k + 1.
IntDim : ∀ {n p r} → ℕ → Matrix n p → Matrix n r → Set
IntDim {p = p} {r} k A B = ¬ Rk (suc (p + r ∸ k)) (cat A B)

intdim⇔rank : ∀ {n p r} k (A : Matrix n p) (B : Matrix n r) → IntDim k A B ⇔ Solve.rank (cat A B) ≤ p + r ∸ k
intdim⇔rank {p = p} {r} k A B = mk⇔
  (λ h → ℕP.≮⇒≥ (λ lt → h (Equivalence.from (Rk⇔rank _ (cat A B)) lt)))
  (λ le rk → ℕP.≤⇒≯ le (Equivalence.to (Rk⇔rank _ (cat A B)) rk))
