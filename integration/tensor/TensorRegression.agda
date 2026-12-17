{-# OPTIONS --safe --without-K #-}
module TensorRegression where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Data.Bool.Base using (Bool; true; _∧_; if_then_else_)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (does)
open import Algebra.Bundles using (CommutativeRing)
private base = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing
open import TensorClient Z.+-*-commutativeRing
open import Polynomial.ListRing Z.+-*-commutativeRing using (polyRing)
open import Tensor.Schonhage base polyRing laws 1 2
open import Tensor.Decomposition base using (Exact; eval)
open import Tensor.Legwise using (module Ops)
open Ops base using (power)

seven : Approx target 2 7
seven = simultaneous

expanded : Exact target 42
expanded = exact seven

squared : Exact (power target 2) 735
squared = powers seven 2

private
  all : ∀ n → (Fin n → Bool) → Bool
  all zero f = true
  all (suc n) f = f zero ∧ all n (λ i → f (suc i))

  -- Independent support table. Output 0 is the scalar product.
  expected : ℕ → ℕ → ℕ → ℤ
  expected 2 3 0 = + 1
  expected 3 4 0 = + 1
  expected _ _ 0 = + 0
  expected i j (suc p) =
    if (i Data.Nat.Base.<ᵇ 2) ∧ (j Data.Nat.Base.<ᵇ 3) ∧ ((3 * i + j) ≡ᵇ p) then + 1 else + 0

allEntries : Bool
allEntries = all 4 λ i → all 5 λ j → all 7 λ k →
  does (eval (Exact.terms expanded) (i , j , k , tt) Z.≟ expected (toℕ i) (toℕ j) (toℕ k))

powerEntry : ℤ
powerEntry = eval (Exact.terms squared) (zero , zero , suc (suc (suc (suc (suc (suc (suc (suc zero))))))) , tt)

import Addition
import Tensor.Formula base as Formula

-- Contract with the all-ones vector on each leg. The support has 2 + 6 entries.
mass : ℤ
mass = Formula.run (Circuit.formula seven) (λ _ → + 1)
