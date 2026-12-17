{-# OPTIONS --safe --without-K #-}
-- CoqEAL Smith_unicity specialized to nonnegative integer pivots.
module Integer.SmithUnique where

open import Data.Nat.Base using (ℕ; suc; zero; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
import Data.Nat.Divisibility as ND
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (∣⇒∣ᵤ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Corner Z.+-*-commutativeRing using (corner-cong)
open import Matrix.Equivalence Z.+-*-commutativeRing using (Equivalent; eq-trans)
open import Integer.Smith using (Result; Smith; no-rows; no-cols; zeros; pivot)
open Result
open import Integer.SmithPrefix using (prefix)
open import Integer.SmithDivisors using (module Divisors)

private
  variable m n : ℕ

prefix-unique : {A : Matrix m n} (r t : Result A) → ∀ k → k ≤ m → k ≤ n →
  prefix (normal r) k ≡ prefix (normal t) k
prefix-unique r t k p q = ND.∣-antisym
  (∣⇒∣ᵤ (Divisors.greatest t p q _ (Divisors.divides r k)))
  (∣⇒∣ᵤ (Divisors.greatest r p q _ (Divisors.divides t k)))

recover : {A B : Matrix m n} (s : Smith A) (t : Smith B) →
  (∀ k → k ≤ m → k ≤ n → prefix s k ≡ prefix t k) → A ≋ B
recover {zero} s t h ()
recover {suc m} {zero} s t h i ()
recover {suc m} {suc n} (zeros A e) (zeros B f) h = ≋-trans e (≋-sym f)
recover {suc m} {suc n} (zeros A e) (pivot d B f dv t) h with h 1 (s≤s z≤n) (s≤s z≤n)
... | ()
recover {suc m} {suc n} (pivot d A e dv s) (zeros B f) h with h 1 (s≤s z≤n) (s≤s z≤n)
... | ()
recover (pivot d A e dv s) (pivot b B f bv t) h
  with N.*-cancelʳ-≡ (suc d) (suc b) 1 (h 1 (s≤s z≤n) (s≤s z≤n))
... | refl = ≋-trans e (≋-trans (corner-cong refl (recover s t λ k p q →
  N.*-cancelˡ-≡ (prefix s k) (prefix t k) (suc d) (h (suc k) (s≤s p) (s≤s q)))) (≋-sym f))

unique : {A : Matrix m n} (r t : Result A) → D r ≋ D t
unique r t = recover (normal r) (normal t) (prefix-unique r t)

invariant : {A B : Matrix m n} → Equivalent A B → (r : Result A) (t : Result B) → D r ≋ D t
invariant e r t = unique r (record { D = D t ; equivalent = eq-trans e (equivalent t) ; normal = normal t })
