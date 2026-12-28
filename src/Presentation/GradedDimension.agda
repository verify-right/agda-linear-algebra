{-# OPTIONS --safe --without-K #-}
-- Dimension of a kernel-presented subspace splits along any linear map π:
--     dim ker H = dim π(ker H) + dim (ker H ∩ ker π).
-- Here dim ker H = nullity H, dim π(ker H) = rank (π·K_H) (`Presentation.KernelRestriction`), and
-- ker H ∩ ker π = ker [H; π]. For a coordinate projection π onto grade i, this is the telescoping step
--     dim (S ∩ F≥i) = dim gr_i S + dim (S ∩ F≥i+1)
-- behind `length_associatedGraded` in Alpöge, `RationalAbc/LocalEstimate/BlockDiagonal.lean`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.GradedDimension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_+_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Data.Nat.Properties using (+-assoc)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import Matrix.Concat using (vcat)
open import Presentation.KernelRestriction isField inverse nontrivial using (stack-nullity)

module _ {m s n : ℕ} (H : Matrix m n) (π : Matrix s n) where

  split-dimension : Solve.nullity H ≡ Solve.rank (π ∙ K H) + Solve.nullity (vcat H π)
  split-dimension = trans (sym (Solve.rank-nullity (π ∙ K H)))
    (cong (Solve.rank (π ∙ K H) +_) (sym (stack-nullity H π)))

------------------------------------------------------------------------
-- A filtration by several projections. `Flag n m m′` lists projections π₁, …, π_k : s_i × n; the stacked matrix
-- [H; π₁; …; π_k] has m′ = m + s₁ + … + s_k rows. Peeling one projection at a time gives the dimension law
--     dim S = Σ_i dim gr_i S + dim (S ∩ ker π₁ ∩ … ∩ ker π_k),     gr_i S = π_i (S ∩ ker π₁ ∩ … ∩ ker π_{i−1}).

data Flag (n : ℕ) : ℕ → ℕ → Set where
  []  : ∀ {m} → Flag n m m
  _∷_ : ∀ {m s m′} → Matrix s n → Flag n (m + s) m′ → Flag n m m′

stackAll : ∀ {m m′ n} → Matrix m n → Flag n m m′ → Matrix m′ n
stackAll H []       = H
stackAll H (π ∷ F)  = stackAll (vcat H π) F

-- Σ_i rank (π_i ∙ K(H; π₁; …; π_{i−1})).
gradedDimension : ∀ {m m′ n} → Matrix m n → Flag n m m′ → ℕ
gradedDimension H []       = 0
gradedDimension H (π ∷ F)  = Solve.rank (π ∙ K H) + gradedDimension (vcat H π) F

graded-dimension-law : ∀ {m m′ n} (H : Matrix m n) (F : Flag n m m′) →
  Solve.nullity H ≡ gradedDimension H F + Solve.nullity (stackAll H F)
graded-dimension-law H []      = refl
graded-dimension-law H (π ∷ F) = trans (split-dimension H π)
  (trans (cong (Solve.rank (π ∙ K H) +_) (graded-dimension-law (vcat H π) F))
         (sym (+-assoc (Solve.rank (π ∙ K H)) (gradedDimension (vcat H π) F) _)))
