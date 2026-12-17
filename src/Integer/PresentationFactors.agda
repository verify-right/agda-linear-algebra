{-# OPTIONS --safe --without-K #-}
-- Relation matrices may have different numbers of rows.
module Integer.PresentationFactors where

open import Data.Nat.Base using (ℕ; suc; zero; _≤_; s≤s; z≤n)
import Data.Nat.Properties as N
import Data.Nat.Divisibility as ND
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣⇒∣ᵤ; divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Determinant Z.+-*-commutativeRing using (det-cong)
open import Data.Product.Base using (_,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Freyd.RelativeImage Z.+-*-commutativeRing using (Through)
open import Integer.Smith using (Result; Smith; no-rows; no-cols; zeros; pivot)
open Result
open import Integer.SmithPrefix using (prefix; factor)
open import Integer.SmithDivisors using (module Divisors; Divides; transport)

private
  variable m n p q : ℕ

  bound : {A : Matrix m n} (s : Smith A) (k : ℕ) →
    prefix s k ≡ 0 ⊎ (k ≤ m × k ≤ n)
  bound s zero = inj₂ (z≤n , z≤n)
  bound (no-rows _) (suc k) = inj₁ refl
  bound (no-cols _) (suc k) = inj₁ refl
  bound (zeros _ _) (suc k) = inj₁ refl
  bound (pivot d B e dv s) (suc k) with bound s k
  ... | inj₂ (u , v) = inj₂ (s≤s u , s≤s v)
  ... | inj₁ h = inj₁ (trans (cong (Data.Nat.Base._*_ (suc d)) h) (N.*-zeroʳ (suc d)))

greatest : {A : Matrix m n} (r : Result A) (k : ℕ) (d : ℤ) → Divides A k d → d ∣ + prefix (normal r) k
greatest r k d h with bound (normal r) k
... | inj₂ (u , v) = Divisors.greatest r u v d h
... | inj₁ e = subst (λ l → d ∣ + l) (sym e) (divides (+ 0) (sym (Z.*-zeroˡ d)))

monotone : {A : Matrix m n} {B : Matrix p n} (r : Result A) (t : Result B) →
  Through A B → ∀ k → + prefix (normal r) k ∣ + prefix (normal t) k
monotone {A = A} r t (L , e) k = greatest t k _ λ i j →
  subst (_ ∣_) (det-cong (λ u v → trans (sym (·-assoc L A I (i u) (j v)))
    (trans (·-identityʳ (L · A) (i u) (j v)) (e (i u) (j v)))))
    (transport {A = A} (Divisors.divides r k) (λ u → L (i u)) (λ a v → I a (j v)))

private
  vanishes : {A : Matrix m n} (s : Smith A) → prefix s 1 ≡ 0 → ∀ i → factor s i ≡ 0
  vanishes (pivot _ _ _ _ _) ()
  vanishes (no-rows _) h i = refl
  vanishes (no-cols _) h i = refl
  vanishes (zeros _ _) h i = refl

  recover : {A : Matrix m n} {B : Matrix p q} (s : Smith A) (t : Smith B) →
    (∀ k → prefix s k ≡ prefix t k) → ∀ i → factor s i ≡ factor t i
  recover s t h zero = N.*-cancelʳ-≡ (factor s 0) (factor t 0) 1 (h 1)
  recover (pivot d A e dv s) (pivot b B f bv t) h (suc i)
    with N.*-cancelʳ-≡ (suc d) (suc b) 1 (h 1)
  ... | refl = recover s t (λ k → N.*-cancelˡ-≡ (prefix s k) (prefix t k) (suc d) (h (suc k))) i
  recover (no-rows _) t h i = sym (vanishes t (sym (h 1)) i)
  recover (no-cols _) t h i = sym (vanishes t (sym (h 1)) i)
  recover (zeros _ _) t h i = sym (vanishes t (sym (h 1)) i)
  recover s (no-rows _) h i = vanishes s (h 1) i
  recover s (no-cols _) h i = vanishes s (h 1) i
  recover s (zeros _ _) h i = vanishes s (h 1) i

same-factors : {A : Matrix m n} {B : Matrix p n} (r : Result A) (t : Result B) →
  Through A B → Through B A → ∀ i → factor (normal r) i ≡ factor (normal t) i
same-factors r t f g = recover (normal r) (normal t) λ k →
  ND.∣-antisym (∣⇒∣ᵤ (monotone r t f k)) (∣⇒∣ᵤ (monotone t r g k))
