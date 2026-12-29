{-# OPTIONS --safe --without-K #-}
-- A `ValSystem` of ℤ[√d] at every prime p, for every integer d.
--
-- Write d = c²e. For e, the prime p is classified by decidable tests:
--   p ∣ e                      ramified: one ideal of degree 1 (`ramified-system`);
--   p odd, p ∤ e, e a square   split: two ideals of degree 1 (Hensel, `split-system`);
--   p odd, p ∤ e, e a nonsquare mod p
--                              inert: one ideal of degree 2 (`inert-system`);
--   p = 2, e ≡ 1 (mod 8)       split, with the 2-adic root (`split-system-2`);
--   p = 2, e ≡ 5 (mod 8)       inert in the maximal order (`two-inert-system`);
--   p = 2, other e             ramified (`ramified-system`).
-- The system for d = c²e is the pullback along x + y√d ↦ x + cy√e (`pullback`).
-- When e is squarefree this is the factorisation of p in the maximal order of ℚ(√e); in the ramified branch the
-- one-ideal system is also correct (but coarser) if p² ∣ e.
module Arithmetic.QuadraticAllPrimes where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_%ℕ_; _/ℕ_; a≡a%ℕn+[a/ℕn]*n)
open import Data.Integer.Divisibility.Signed using (_∣?_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.HeightLeIdeal using (ValSystem)
open import Arithmetic.QuadraticValSystems using (ramified-system; inert-system)
open import Arithmetic.QuadraticSplitSystem using (split-system)
open import Arithmetic.QuadraticClassification using (classify)
open import Arithmetic.QuadraticTwoAdic using (split-system-2)
open import Arithmetic.QuadraticTwoInert using (two-inert-system)
open import Arithmetic.QuadraticNonMaximal using (D; pullback)
open import Data.Sum.Base using (inj₁; inj₂)

private
  -- e = r + 8t with r = e mod 8.
  mod8 : ∀ e → e ≡ + (e %ℕ 8) +ᶻ (+ 8) *ᶻ (e /ℕ 8)
  mod8 e = P.trans (a≡a%ℕn+[a/ℕn]*n e 8) (P.cong (λ z → + (e %ℕ 8) +ᶻ z) (ZP.*-comm (e /ℕ 8) (+ 8)))

  at2 : ∀ {q} (pp : Prime (base q)) (e : ℤ) → base q ≡ 2 → ValSystem e q
  at2 {q} pp e b = go (e %ℕ 8) (mod8 e)
    where
    go : ∀ r → e ≡ + r +ᶻ (+ 8) *ᶻ (e /ℕ 8) → ValSystem e q
    go 1 h = split-system-2 e (e /ℕ 8) h pp b
    go 5 h = two-inert-system pp b e (e /ℕ 8) h
    go _ _ = ramified-system q pp

-- Every prime of ℤ[√e].
system-sqfree : ∀ q (pp : Prime (base q)) (e : ℤ) → ValSystem e q
system-sqfree q pp e with base q ≟ 2
... | yes b = at2 pp e b
... | no odd with + base q ∣? e
...   | yes _ = ramified-system q pp
...   | no nd with classify pp odd nd
...     | inj₁ R = split-system pp R
...     | inj₂ nr = inert-system pp nr

-- Every prime of ℤ[√d], d = c²e.
system-scaled : ∀ q (pp : Prime (base q)) (c e : ℤ) → ValSystem (D c e) q
system-scaled q pp c e = pullback c e (system-sqfree q pp e)

-- Every integer d (take c = 1, e = d).
val-system : ∀ q (pp : Prime (base q)) (d c e : ℤ) → d ≡ (c ℤ.* c) ℤ.* e → ValSystem d q
val-system q pp d c e h = P.subst (λ z → ValSystem z q) (P.sym h) (system-scaled q pp c e)
