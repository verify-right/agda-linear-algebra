{-# OPTIONS --safe --without-K #-}
-- Rank over a finite field under selection of rows and columns.
--
-- The matrix (λ i j → M (f i) (g j)) is a product Sel · M · Selᵀ of M with the 0/1 matrices of f and g, so its rank
-- is at most the rank of M (`rank-reindex-≤`). The maps f and g may repeat or omit indices. If every column of M
-- is selected, the rank is unchanged (`rank-reindex-cols`).
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I, §3 (rank of a product).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankReindex {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym)
open import Data.Fin.Properties using (_≟_)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (rank-productˡ)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)

rank-reindex-≤ : ∀ {m n a b} (f : Fin a → Fin m) (g : Fin b → Fin n) (M : Matrix m n) →
  Solve.rank (λ i j → M (f i) (g j)) ≤ Solve.rank M
rank-reindex-≤ {m} {n} {a} {b} f g M =
  ≤-trans (≤-trans (≤-reflexive (rank-cong eq)) (Product.rank-productʳ N C)) (rank-productˡ Sel M)
  where
  Sel : Matrix a m
  Sel i k = Id m (f i) k
  C : Matrix n b
  C j l = Id n j (g l)
  N : Matrix a n
  N = Sel ∙ M
  eq : (λ i j → M (f i) (g j)) ≈ (N ∙ C)
  eq i l = sym (trans (dot-col (N i) (g l)) (dot-row (f i) (λ k → M k (g l))))

rank-reindex-cols : ∀ {m n k} (M : Matrix m n) (π : Fin k → Fin n) (ρ : Fin n → Fin k) → (∀ j → π (ρ j) ≡ j) →
  Solve.rank (λ i j → M i (π j)) ≡ Solve.rank M
rank-reindex-cols M π ρ πρ = ≤-antisym (rank-reindex-≤ id π M)
  (≤-trans (≤-reflexive (rank-cong (λ i j → cong (M i) (sym (πρ j))))) (rank-reindex-≤ id ρ (λ i j → M i (π j))))
