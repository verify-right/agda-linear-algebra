{-# OPTIONS --safe --without-K #-}
-- The uniformizer of ℤ at a prime p, with size ν = |·|.
-- Instance of `Algebra.UniformizerValuation`; the valuation it yields agrees
-- with `NumberTheory.IntegerValuation` (agda-number-theory), which is built
-- on the natural-number factorization instead.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. II, §5 (ℤ is a PID);
--   Euclid's lemma for primes.
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
import Data.Nat.Primality as Pr
import Data.Nat.Divisibility as ND
open import Data.Integer.Base as ℤ using (ℤ; +_; +0; ∣_∣)
import Data.Integer.Properties as ℤP
import Data.Integer.Divisibility.Signed as ZD
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
module Algebra.UniformizerValuationInteger (q : ℕ) (pp : Pr.Prime (suc (suc q))) where

private p = suc (suc q)

open import Algebra.UniformizerValuation ℤP.+-*-commutativeRing
open import Relation.Nullary using (¬_)

-- π ∣ x in the ring sense x = π·y, and in the library's signed sense.
to : ∀ {x} → ZD._∣_ (+ p) x → Dvd (+ p) x
to (ZD.divides q eq) = q , P.trans eq (ℤP.*-comm q (+ p))

from : ∀ {x} → Dvd (+ p) x → ZD._∣_ (+ p) x
from (q , eq) = ZD.divides q (P.trans eq (ℤP.*-comm (+ p) q))

-- m < p·m for m > 0, since p ≥ 2.
lt′ : ∀ k → suc k < p ℕ.* suc k
lt′ k = s≤s (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm 1 k)) (ℕP.+-monoʳ-≤ k (s≤s z≤n)))

-- |x| = p·|y| and x ≠ 0 give |y| < |x|, since p ≥ 2.
shrink-ℤ : ∀ {x y} → ¬ (x ≡ +0) → x ≡ + p ℤ.* y → ∣ y ∣ < ∣ x ∣
shrink-ℤ {x} {y} x≢0 eq = go ∣ y ∣ refl
  where
    abs-eq : ∣ x ∣ ≡ p ℕ.* ∣ y ∣
    abs-eq = P.trans (P.cong ∣_∣ eq) (ℤP.abs-* (+ p) y)
    go : ∀ m → ∣ y ∣ ≡ m → ∣ y ∣ < ∣ x ∣
    go zero e = ⊥-elim (x≢0 (P.trans eq (P.trans (P.cong (+ p ℤ.*_) (ℤP.∣n∣≡0⇒n≡0 e)) (ℤP.*-zeroʳ (+ p)))))
    go (suc k) e = P.subst₂ _<_ (P.sym e) (P.sym (P.trans abs-eq (P.cong (p ℕ.*_) e))) (lt′ k)

-- p is not a unit: p ∣ 1 would give p = 1.
nonunit-ℤ : ¬ Dvd (+ p) (+ 1)
nonunit-ℤ d with ND.∣1⇒≡1 (ZD.∣⇒∣ᵤ (from d))
... | ()

-- Euclid's lemma at ℤ.
prime-ℤ : ∀ {a b} → Dvd (+ p) (a ℤ.* b) → Dvd (+ p) a ⊎ Dvd (+ p) b
prime-ℤ {a} {b} d with Pr.euclidsLemma ∣ a ∣ ∣ b ∣ pp (P.subst (p ND.∣_) (ℤP.abs-* a b) (ZD.∣⇒∣ᵤ (from d)))
... | inj₁ h = inj₁ (to (ZD.∣ᵤ⇒∣ h))
... | inj₂ h = inj₂ (to (ZD.∣ᵤ⇒∣ h))

integral-ℤ : ∀ {a b} → a ℤ.* b ≡ +0 → a ≡ +0 ⊎ b ≡ +0
integral-ℤ {a} {b} eq with ℤP.m*n≡0⇒m≡0∨n≡0 a eq
... | r = r

-- ℤ at p.
ℤ-uniformizer : Uniformizer
ℤ-uniformizer = record
  { π = + p
  ; π≢0 = λ ()
  ; nonunit = nonunit-ℤ
  ; integral = λ {a} {b} → integral-ℤ {a} {b}
  ; prime = prime-ℤ
  ; div? = λ x → Dec.map′ to from (+ p ZD.∣? x)
  ; ν = ∣_∣
  ; shrink = shrink-ℤ
  }
  where import Relation.Nullary.Decidable as Dec
