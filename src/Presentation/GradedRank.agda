{-# OPTIONS --safe --without-K #-}
-- Rank of the block diagonal of a graded block-triangular matrix, for any number of grades.
--
-- `Staircase M r` says M is built from the empty matrix by repeatedly adding a block row and column
-- (`Presentation.BlockRank.triangular`), and r is the sum of the ranks of the diagonal blocks.
-- Induction on the staircase with `rank-triangular` gives  r ≤ rank M  (`staircase-rank`):
-- the block diagonal of a filtration-stable map has rank at most the rank of the map.
-- Source: Alpöge, `RationalAbc/LocalEstimate/BlockDiagonal.lean`, `operatorRank_blockDiagonal_le`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.GradedRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; _+_; z≤n)
open import Data.Nat.Properties using (+-monoʳ-≤; ≤-trans)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import Presentation.BlockRank isField inverse nontrivial using (triangular; rank-triangular)

data Staircase : ∀ {m n} → Matrix m n → ℕ → Set where
  empty : (M : Matrix 0 0) → Staircase M 0
  step  : ∀ {m₁ m₂ n₁ n₂ r} (P : Matrix m₁ n₁) (Q : Matrix m₁ n₂) (R : Matrix m₂ n₂) →
          Staircase R r → Staircase (triangular P Q R) (Solve.rank P + r)

staircase-rank : ∀ {m n} {M : Matrix m n} {r} → Staircase M r → r ≤ Solve.rank M
staircase-rank (empty M) = z≤n
staircase-rank (step P Q R s) = ≤-trans (+-monoʳ-≤ (Solve.rank P) (staircase-rank s)) (rank-triangular P Q R)
