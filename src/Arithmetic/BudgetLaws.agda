{-# OPTIONS --safe --without-K #-}
-- Laws of the prime budget ∏_{q∈S} (q+2)^{e q} (`Arithmetic.PrimeBudget.budget`): it is positive, equal to 1 for the
-- zero exponent vector, and turns sums of exponent vectors into products.
module Arithmetic.BudgetLaws where

open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _^_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Arithmetic.PrimeBudget using (base; budget)
open +-*-Solver

budget-+ : ∀ e f xs → budget (λ q → e q + f q) xs ≡ budget e xs * budget f xs
budget-+ e f [] = refl
budget-+ e f (q ∷ xs) = P.trans (P.cong₂ _*_ (NP.^-distribˡ-+-* (base q) (e q) (f q)) (budget-+ e f xs))
  (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (base q ^ e q) (base q ^ f q) (budget e xs) (budget f xs))

budget-zero : ∀ xs → budget (λ _ → 0) xs ≡ 1
budget-zero [] = refl
budget-zero (q ∷ xs) = P.trans (NP.*-identityˡ _) (budget-zero xs)

budget-pos : ∀ e xs → 1 ≤ budget e xs
budget-pos e [] = NP.≤-refl
budget-pos e (q ∷ xs) = NP.*-mono-≤ (NP.m^n>0 (base q) (e q)) (budget-pos e xs)
  where instance _ : NonZero (base q)
                 _ = _
