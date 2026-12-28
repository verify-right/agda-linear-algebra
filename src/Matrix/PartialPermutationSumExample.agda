{-# OPTIONS --safe --without-K #-}
-- dsum M M of the 3 × 2 matrix M of `Matrix.PartialPermutationExample` is a 6 × 4 partial permutation matrix of rank 4:
-- every 5-minor vanishes and the 4-minor on the shifted ones is 1.
module Matrix.PartialPermutationSumExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Matrix.DirectSum +-*-commutativeRing using (dsum)
open import Matrix.Determinant +-*-commutativeRing using (det)
open import Matrix.PartialPermutation +-*-commutativeRing
open import Matrix.PartialPermutationSum +-*-commutativeRing using (pp-dsum)
open import Matrix.PartialPermutationExample using (M; pp)

pp² : PP (dsum M M) 4
pp² = pp-dsum pp pp

leading : det (λ a b → dsum M M (PP.ι pp² a) (PP.κ pp² b)) ≡ + 1
leading = pp-leading pp²

vanishing : (i : Fin 5 → Fin 6) (j : Fin 5 → Fin 4) → det (λ a b → dsum M M (i a) (j b)) ≡ + 0
vanishing = pp-vanishing pp²
