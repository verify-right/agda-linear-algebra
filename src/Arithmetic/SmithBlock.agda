{-# OPTIONS --safe --without-K #-}
-- A block of consecutive Smith factors is determined by minors (over ℤ).
--
-- For an integer matrix A with Smith factors f₀ ∣ f₁ ∣ …, write gₖ = f₀⋯f_{k−1} (the gcd of the k×k minors:
-- `Integer.SmithDivisors.Divisors.divides` and `greatest`). Then for gₖ ≠ 0 and k + r ≤ m, n, the product
-- fₖ⋯f_{k+r−1} of the next r factors is characterised by minors alone (`block-char`):
--   q ∣ fₖ⋯f_{k+r−1}  ⇔  q·gₖ divides every (k+r)×(k+r) minor of A.
-- Taking p-adic valuations gives the ℤ case of the block-length statement behind [BKF] §1.5.3 Lemma 5
-- (sums of consecutive invariants from Fitting ideals). The DVR statement is not proved here.
module Arithmetic.SmithBlock where

open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; _*_; NonZero)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-trans; *-cancelʳ-∣; *-monoˡ-∣)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Result; Smith)
open import Integer.SmithPrefix using (product; prefix; factor)
open import Integer.SmithDivisors using (Divides; module Divisors)

-- product g (k + r) = product g k · product (g ∘ (k +_)) r.
product-split : ∀ (g : ℕ → ℕ) k r → product g (k N.+ r) ≡ product g k N.* product (λ i → g (k N.+ i)) r
product-split g zero r = sym (NP.+-identityʳ (product g r))
product-split g (suc k) r =
  trans (cong (g 0 N.*_) (product-split (λ i → g (suc i)) k r)) (sym (NP.*-assoc (g 0) _ _))

block : ∀ {m n} {A : Matrix m n} → Smith A → ℕ → ℕ → ℕ
block s k r = product (λ i → factor s (k N.+ i)) r

module _ {m n} {A : Matrix m n} (res : Result A) where
  open Result res using (normal)
  open Divisors res using (divides; greatest)

  block-char : ∀ k r → k N.+ r ≤ m → k N.+ r ≤ n → .{{_ : NonZero (+ prefix normal k)}} → ∀ q →
               (q ∣ + block normal k r → Divides A (k N.+ r) (q * + prefix normal k))
             × (Divides A (k N.+ r) (q * + prefix normal k) → q ∣ + block normal k r)
  block-char k r p₁ p₂ q = to , from
    where
    g = + prefix normal k
    split : + prefix normal (k N.+ r) ≡ + block normal k r * g
    split = trans (cong +_ (trans (product-split (factor normal) k r) (NP.*-comm (prefix normal k) _)))
                  (Z.pos-* (block normal k r) (prefix normal k))
    to : q ∣ + block normal k r → Divides A (k N.+ r) (q * g)
    to h i j = ∣-trans (subst (q * g ∣_) (sym split) (*-monoˡ-∣ g h)) (divides (k N.+ r) i j)
    from : Divides A (k N.+ r) (q * g) → q ∣ + block normal k r
    from h = *-cancelʳ-∣ g (subst (q * g ∣_) split (greatest p₁ p₂ (q * g) h))
