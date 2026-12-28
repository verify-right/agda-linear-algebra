{-# OPTIONS --safe --without-K #-}

-- For integer matrices A and B, write gₖ for the gcd of the k-minors.
-- Cauchy–Binet gives gₖ(A) gₖ(B) ∣ gₖ(AB) (SmithProduct.prefix-mul).
-- With vₚ(0) = ∞ this compares sums of the k smallest Smith exponents
-- even when a matrix is singular. No total degree is subtracted.
-- At k within all three ranks, finite-prefix-inequality recovers the
-- ordinary integer comparison used in RelativePositionMatrixBridge.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RelativePositionSingular (q : ℕ) (pp : Prime (suc (suc q))) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.List.Base using (List; map; length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base as ℕ using (zero; s≤s; z≤n; _≤_; >-nonZero)
open import Data.Nat.Properties using (m≤n+m)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Unit.Base using (tt)
open import Integer.Smith using (Result; Smith; normal; no-rows; no-cols; zeros; pivot)
open import Integer.SmithPrefix using (prefix; product)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import NumberTheory.IntegerValuation q using (ℕ∞; _+∞_; _≤∞_; v∞; v∞-mul; v∞-nonzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.Majorization using (P)
import NumberTheory.Valuation q as NV
import Data.Nat.Properties as NP
import Data.List.Properties as LP
import Relation.Binary.PropositionalEquality as PE
open import Arithmetic.SmithExtended q using (sum∞; prefix∞)
open import Arithmetic.SmithPAdic q using (pivots; profile)
open import Arithmetic.SmithProduct using (prefix-mul)

-- Matrices: valuation of the prefix product

prof : ∀ {m n} {A : Matrix m n} → Smith A → List ℤ
prof sm = map +_ (profile sm)

length-prof : ∀ {m n} {A : Matrix m n} (sm : Smith A) → length (prof sm) ≡ length (pivots sm)
length-prof sm = PE.trans (LP.length-map +_ (profile sm)) (LP.length-map _ (pivots sm))

prefix-pos : ∀ {m n} {A : Matrix m n} (s : Smith A) k → k ≤ length (pivots s) → 0 ℕ.< prefix s k
prefix-pos s zero _ = s≤s z≤n
prefix-pos (no-rows _) (suc k) ()
prefix-pos (no-cols _) (suc k) ()
prefix-pos (zeros _ _) (suc k) ()
prefix-pos (pivot d _ _ _ s) (suc k) (s≤s h) = NP.*-mono-< {0} {suc d} {0} {prefix s k} (s≤s z≤n) (prefix-pos s k h)

val-one : NV.valuation 1 ≡ 0
val-one = NP.+-cancelˡ-≡ (NV.valuation 1) _ 0 (PE.trans (PE.sym (NV.valuation-mul pp 1 1)) (PE.sym (NP.+-identityʳ (NV.valuation 1))))

val-prefix : ∀ {m n} {A : Matrix m n} (s : Smith A) k (h : k ≤ length (pivots s)) →
  + NV.valuation (prefix s k) {{ℕ.>-nonZero (prefix-pos s k h)}} ≡ P k (prof s)
val-prefix s zero h = PE.cong +_ val-one
val-prefix (no-rows _) (suc k) ()
val-prefix (no-cols _) (suc k) ()
val-prefix (zeros _ _) (suc k) ()
val-prefix (pivot d _ _ _ s) (suc k) (s≤s h) =
  PE.trans (PE.cong +_ (NV.valuation-mul pp (suc d) (prefix s k) {{_}} {{ℕ.>-nonZero (prefix-pos s k h)}}))
    (PE.trans (Z.pos-+ (NV.valuation (suc d)) (NV.valuation (prefix s k) {{ℕ.>-nonZero (prefix-pos s k h)}})) (PE.cong (λ t → + NV.valuation (suc d) + t) (val-prefix s k h)))

private
  variable
    m n l : ℕ
    A : Matrix m n

  add-bound : ∀ x y → y ≤∞ (x +∞ y)
  add-bound nothing _ = tt
  add-bound (just _) nothing = tt
  add-bound (just x) (just y) = m≤n+m y x

-- The quotient adds a nonnegative exponent, possibly infinite.
v∞-dvd : ∀ a b → a ∣ b → v∞ a ≤∞ v∞ b
v∞-dvd a b (divides u e) =
  subst (v∞ a ≤∞_) (sym (trans (cong v∞ e) (v∞-mul pp u a))) (add-bound (v∞ u) (v∞ a))

private
  val-product : ∀ f k → v∞ (+ product f k) ≡ sum∞ (λ i → v∞ (+ f i)) k
  val-product f zero = trans (v∞-nonzero (+ 1)) (cong just val-one)
  val-product f (suc k) =
    trans (cong v∞ (Z.pos-* (f 0) (product tail k)))
      (trans (v∞-mul pp (+ f 0) (+ product tail k))
             (cong (v∞ (+ f 0) +∞_) (val-product tail k)))
    where
    tail : ℕ → ℕ
    tail i = f (suc i)

val-prefix∞ : ∀ (s : Smith A) k → v∞ (+ prefix s k) ≡ prefix∞ s k
val-prefix∞ s = val-product (Integer.SmithPrefix.factor s)

-- The witness gives both finiteness and the value in the integer profile.
finite-prefix : ∀ (s : Smith A) k → k ≤ length (pivots s) →
  ∃ λ a → (prefix∞ s k ≡ just a) × (+ a ≡ P k (prof s))
finite-prefix s k h = _ , trans (sym (val-prefix∞ s k))
  (v∞-nonzero (+ prefix s k) {{>-nonZero (prefix-pos s k h)}}) , val-prefix s k h

private
  finite-order : ∀ {a b c} {x y z : ℕ∞} →
    (∃ λ i → (x ≡ just i) × (+ i ≡ a)) →
    (∃ λ j → (y ≡ just j) × (+ j ≡ b)) →
    (∃ λ k → (z ≡ just k) × (+ k ≡ c)) →
    (x +∞ y) ≤∞ z → a ℤ.+ b ℤ.≤ c
  finite-order (i , refl , refl) (j , refl , refl) (k , refl , refl) p =
    subst (ℤ._≤ + k) (Z.pos-+ i j) (+≤+ p)

module _ {m n l} {A : Matrix m n} {B : Matrix n l}
         (rA : Result A) (rB : Result B) (rC : Result (A · B)) where
  private
    sA = normal rA
    sB = normal rB
    sC = normal rC

  prefix-inequality∞ : ∀ k → k ≤ m → k ≤ l →
    (prefix∞ sA k +∞ prefix∞ sB k) ≤∞ prefix∞ sC k
  prefix-inequality∞ k km kl =
    subst₂ _≤∞_ (trans (v∞-mul pp (+ prefix sA k) (+ prefix sB k))
                       (cong₂ _+∞_ (val-prefix∞ sA k) (val-prefix∞ sB k)))
                (val-prefix∞ sC k)
                (v∞-dvd (+ prefix sA k * + prefix sB k) (+ prefix sC k)
                  (prefix-mul rA rB rC k km kl))

  finite-prefix-inequality : ∀ k → k ≤ m → k ≤ l →
    k ≤ length (pivots sA) → k ≤ length (pivots sB) → k ≤ length (pivots sC) →
    P k (prof sA) ℤ.+ P k (prof sB) ℤ.≤ P k (prof sC)
  finite-prefix-inequality k km kl ha hb hc =
    finite-order (finite-prefix sA k ha) (finite-prefix sB k hb) (finite-prefix sC k hc)
                 (prefix-inequality∞ k km kl)
