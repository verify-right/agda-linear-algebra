{-# OPTIONS --safe --without-K #-}
-- Arithmetic Tensor Geometry Done Right, Theorem 13.3, before AM–GM.
module Arithmetic.SmithHadamard where

open import Data.Nat.Base as N using (ℕ)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; +≤+; ∣_∣; _≤_; _*_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (tabulate)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality using (_≢_; sym; subst)
open import Arithmetic.IntegerRational using (ordered; square-nonneg)
open import Matrix.Hadamard Z.+-*-commutativeRing ordered square-nonneg using (norms)
open import Matrix.IntegerHadamard using (hadamard-ℤ)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.SmithPrimeBudget using (module For)
open import Arithmetic.PrimeBudget using (Primes; budget)

square-bound : ∀ {b : ℕ} (x : ℤ) → b N.≤ ∣ x ∣ → + (b N.* b) ≤ x * x
square-bound {b} x le = subst (+ (b N.* b) ≤_) (Z.0≤i⇒+∣i∣≡i (square-nonneg x))
  (+≤+ (subst (b N.* b N.≤_) (sym (Z.abs-* x x)) (NP.*-mono-≤ le le)))

module Comparison {m n} {A} (s : Result {m} {n} A) where
  open Certificate s using (r; d)
  open For s using (weight; minor-bound)

  module Selected (i : Fin r → Fin m) (j : Fin r → Fin n) where
    M : Fin r → Fin r → ℤ
    M a b = A (i a) (j b)

    index-bound : det M ≢ + 0 → + (d N.* d) ≤ norms (tabulate M)
    index-bound ne = Z.≤-trans (square-bound (det M) (Certificate.bound s i j ne)) (hadamard-ℤ M)

    prime-bound : ∀ {qs} → Primes qs → Unique qs → det M ≢ + 0 →
      let b = budget weight qs in + (b N.* b) ≤ norms (tabulate M)
    prime-bound ps us ne = Z.≤-trans (square-bound (det M) (minor-bound ps us i j ne)) (hadamard-ℤ M)
