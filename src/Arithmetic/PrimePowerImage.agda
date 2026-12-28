{-# OPTIONS --safe --without-K #-}
-- For d of valuation a, inputs to multiplication by d modulo p^k
-- are indistinguishable exactly modulo p^(k ∸ a).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.PrimePowerImage (q : ℕ) (prime : Prime (suc (suc q))) where

open import Arithmetic.ScalarImage using (Period; module Image)
open import NumberTheory.Valuation q
open import Data.Nat.Base using (zero; _^_; _∸_)
import Data.Nat.Base as N
import Data.Nat.Properties as P
import Data.Nat.Divisibility as D
open import Data.Integer.Base using (ℤ; ∣_∣; _-_; _*_; +_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣⇒∣ᵤ; ∣ᵤ⇒∣; divides)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)

private
  cancel : ∀ {n} (F : Factorization n) k t →
    (p ^ k D.∣ n N.* t) ⇔ (p ^ (k ∸ exponent F) D.∣ t)
  cancel {n} F k zero = mk⇔ (λ _ → _ D.∣0)
    (λ _ → subst (p ^ k D.∣_) (sym (P.*-zeroʳ n)) (_ D.∣0))
  cancel F k (suc t) = mk⇔
    (λ dv → Equivalence.from reduced (P.m≤n+o⇒m∸n≤o k (exponent F) (Equivalence.to full dv)))
    (λ dv → Equivalence.from full (P.≤-trans (P.m≤n+m∸n k (exponent F))
      (P.+-monoʳ-≤ (exponent F) (Equivalence.to reduced dv))))
    where
    G = factorize (suc t)
    full = divides⇔ (multiply prime F G) k
    reduced = divides⇔ G (k ∸ exponent F)

  difference : ∀ d x y → ∣ d * x - d * y ∣ ≡ ∣ d ∣ N.* ∣ x - y ∣
  difference d x y = trans (cong ∣_∣ (distrib d x y)) (Z.abs-* d (x - y))
    where
    distrib : ∀ a b c → a * b - a * c ≡ a * (b - c)
    distrib = solve-∀

period : ∀ d (F : Factorization ∣ d ∣) k → Period (+ (p ^ k)) d (p ^ (k ∸ exponent F))
period d F k x y = mk⇔
  (λ dv → ∣ᵤ⇒∣ (Equivalence.to law (subst (p ^ k D.∣_) (difference d x y) (∣⇒∣ᵤ dv))))
  (λ dv → ∣ᵤ⇒∣ (subst (p ^ k D.∣_) (sym (difference d x y)) (Equivalence.from law (∣⇒∣ᵤ dv))))
  where
  law = cancel F k ∣ x - y ∣

module Nonzero (d : ℤ) (F : Factorization ∣ d ∣) (k : ℕ) where
  open Image {d = d} {{P.m^n≢0 p (k ∸ exponent F)}} (period d F k) public

zero-period : ∀ k → Period (+ (p ^ k)) (+ 0) 1
zero-period k x y = mk⇔ (λ _ → ∣ᵤ⇒∣ (D.1∣ ∣ x - y ∣)) (λ _ → divides (+ 0) refl)

module Zero (k : ℕ) where
  open Image {d = + 0} (zero-period k) public
