{-# OPTIONS --safe --without-K #-}
module Arithmetic.SmithPrimeBudget where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-refl)
open import Data.Nat.Divisibility using (_∣_; ∣⇒≤)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Integer.Base using (+_; ∣_∣)
import Data.Integer.Properties as Z
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Integer.Smith using (Result)
open import Arithmetic.PrimeBudget
open import Arithmetic.MatrixIndex using (smith-order)
open import Arithmetic.SmithMinor using (module Certificate)
open import Group.ExactIndex using (positive)
open import Data.Fin.Base using (Fin)
import NumberTheory.Valuation

module For {m n} {A} (s : Result {m} {n} A) where
  open Certificate s

  weight : ℕ → ℕ
  weight q = NumberTheory.Valuation.valuation q d {{positive (smith-order s)}}

  divisor : ∀ {qs} → Primes qs → Unique qs → budget weight qs ∣ d
  divisor ps us = combine weight ps us λ q _ →
    let open NumberTheory.Valuation q in
    Equivalence.from (divides⇔ (factorize d {{positive (smith-order s)}}) (weight q)) ≤-refl

  minor-bound : ∀ {qs} → Primes qs → Unique qs → ∀ (i : Fin r → Fin m) (j : Fin r → Fin n) →
    let x = det (λ a b → A (i a) (j b)) in x ≢ + 0 → budget weight qs ≤ ∣ x ∣
  minor-bound ps us i j ne = ≤-trans
    (∣⇒≤ {{positive (smith-order s)}} (divisor ps us)) (bound i j ne)
