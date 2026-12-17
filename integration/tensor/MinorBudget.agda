{-# OPTIONS --safe --without-K #-}
module MinorBudget where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; ∣_∣)
open import Data.Integer.Divisibility.Signed using (_∣_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; ∏)
open import Matrix.IntegerHadamard using (hadamard-ℤ)
open import Integer.Smith using (Result)
open import Integer.Restored using (module Restore)
open import Arithmetic.SmithHadamard using (square-bound)
open import Arithmetic.SmithAMGM using (module Bound)
open import Algebra.SelectedSum using (Injective)

module Minor {m n r} (A G : Matrix m n) (d : ℤ)
  (multiple : ∀ i j → d ∣ G i j)
  (i : Fin r → Fin m) (j : Fin r → Fin n)
  (hi : Injective i) (hj : Injective j)
  (s : Result (λ u v → A (i u) (j v))) where
  module C = Restore (λ u v → A (i u) (j v)) (λ u v → G (i u) (j v)) s d
    (λ u v → multiple (i u) (j v))
  module H = Bound (λ u v → A u v + G u v) i j hi hj

  magnitude = ∣ ∏ C.weight ∣
  squeeze : det C.B ≢ + 0 →
    r N.^ r N.* (magnitude N.* magnitude) N.≤ H.T N.^ r
  squeeze ne = H.amgm-bound magnitude
    (Z.≤-trans (square-bound (det C.B) (C.lower ne)) (hadamard-ℤ C.B))
