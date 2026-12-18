{-# OPTIONS --safe --without-K #-}
-- Coprime integers whose product is an odd power are odd powers.
--
-- If s·a + t·b = 1 and a·b = c^(2m+1) in ℤ, then a = d^(2m+1) and
-- b = e^(2m+1) for explicit integers d, e (`integer-coprime-odd-power`).
-- This specializes `Algebra.CoprimePower.coprime-power` to ℤ, with the gcd
-- certificate of `Integer.Bezout`: the unit η is ±1 and η^(2m+1) = η, so
-- a = (dη)^(2m+1). For even exponents the statement is false for negative
-- a: a = −1, b = −1, c = 1, n = 2 gives a·b = c² but −1 is not a square.
module Algebra.CoprimePowerInteger where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; sym; trans)
open import Integer.Bezout using (Bezout; bezout-of; bezout)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (pow; Coprime; GCD; Unit)

gcdZ : ∀ a b → GCD a b
gcdZ a b with bezout-of a b
... | bezout g a′ b′ s t a≡ b≡ u = record { g = + g ; a₁ = a′ ; b₁ = b′ ; s = s ; t = t ; a≈ = a≡ ; b≈ = b≡ ; unit = u }
  where open import Integer.Bezout using (bezout)

cancelZ : ∀ {g x y} → ¬ g ≡ + 0 → g ℤ.* x ≡ g ℤ.* y → x ≡ y
cancelZ {g} {x} {y} g≢0 e = ZP.*-cancelˡ-≡ g x y {{ℤ.≢-nonZero g≢0}} e

-- Units of ℤ square to 1.
unit-sq : ∀ η → Unit η → η ℤ.* η ≡ + 1
unit-sq η u = go η (NP.m*n≡1⇒m≡1 ∣ η ∣ ∣ Unit.inv u ∣ (trans (sym (ZP.abs-* η (Unit.inv u))) (cong ∣_∣ (Unit.inv-η u))))
  where
  go : ∀ η → ∣ η ∣ ≡ 1 → η ℤ.* η ≡ + 1
  go (+ .1) refl = refl
  go -[1+ .0 ] refl = refl

-- Even numbers 2m by doubling, so literals compute: E 2 = 4.
E : ℕ → ℕ
E zero = 0
E (suc m) = suc (suc (E m))

pow-even : ∀ η m → η ℤ.* η ≡ + 1 → pow η (E m) ≡ + 1
pow-even η zero sq = refl
pow-even η (suc m) sq = trans (sym (ZP.*-assoc η η (pow η (E m)))) (trans (cong (ℤ._* pow η (E m)) sq) (trans (ZP.*-identityˡ _) (pow-even η m sq)))

-- η² = 1 gives η^(2m+1) = η.
pow-odd : ∀ η m → η ℤ.* η ≡ + 1 → pow η (suc (E m)) ≡ η
pow-odd η m sq = trans (cong (η ℤ.*_) (pow-even η m sq)) (ZP.*-identityʳ η)

-- (d·η)^n = d^n·η^n.
a-odd : ∀ a b c m → Coprime a b → a ℤ.* b ≡ pow c (suc (E m)) → Σ ℤ λ d → a ≡ pow d (suc (E m))
a-odd a b c m cop ab with CP.coprime-power (λ x → x ZP.≟ + 0) cancelZ gcdZ a b c (E m) cop ab
... | d , η , u , eq = d ℤ.* η , trans eq (trans (cong (pow d (suc (E m)) ℤ.*_) (sym (pow-odd η m (unit-sq η u)))) (sym (trans (CP.pow-* d η (suc (E m))) refl)))

integer-coprime-odd-power : ∀ a b c m → Coprime a b → a ℤ.* b ≡ pow c (suc (E m)) →
  (Σ ℤ λ d → a ≡ pow d (suc (E m))) × (Σ ℤ λ e → b ≡ pow e (suc (E m)))
integer-coprime-odd-power a b c m cop ab = a-odd a b c m cop ab , a-odd b a c m (CP.coprime-sym cop) (trans (ZP.*-comm b a) ab)
