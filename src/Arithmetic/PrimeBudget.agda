{-# OPTIONS --safe --without-K #-}
-- Combine local divisibility certificates without enumerating all primes.
module Arithmetic.PrimeBudget where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans; 1∣_; ∣1⇒≡1; m∣m*n; *-cancelˡ-∣; *-monoˡ-∣)
open import Data.Nat.Primality using (Prime; euclidsLemma; prime⇒irreducible)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≢_; sym; trans; cong; subst)

-- Use the same offset as NumberTheory.Valuation.
base : ℕ → ℕ
base q = suc (suc q)

Primes : List ℕ → Set
Primes = All (λ q → Prime (base q))

budget : (ℕ → ℕ) → List ℕ → ℕ
budget e [] = 1
budget e (q ∷ qs) = base q ^ e q * budget e qs

private
  not-one : ∀ q → base q ≢ 1
  not-one q ()

  avoid-power : ∀ {q r} → Prime (base q) → Prime (base r) → q ≢ r →
    ∀ k → ¬ base q ∣ base r ^ k
  avoid-power {q} p t ne zero dv = not-one q (∣1⇒≡1 dv)
  avoid-power {q} {r} p t ne (suc k) dv with euclidsLemma (base r) (base r ^ k) p dv
  ... | inj₂ h = avoid-power p t ne k h
  ... | inj₁ h with prime⇒irreducible t h
  ...   | inj₁ e = not-one q e
  ...   | inj₂ e = ne (N.suc-injective (N.suc-injective e))

  avoid : ∀ {q qs} e → Prime (base q) → Primes qs → All (q ≢_) qs → ¬ base q ∣ budget e qs
  avoid {q} e p [] [] dv = not-one q (∣1⇒≡1 dv)
  avoid {q} {r ∷ rs} e p (t ∷ ts) (ne ∷ ns) dv with euclidsLemma (base r ^ e r) (budget e rs) p dv
  ... | inj₁ h = avoid-power p t ne (e r) h
  ... | inj₂ h = avoid e p ts ns h

  strip : ∀ {q y} → Prime (base q) → ¬ base q ∣ y → ∀ k x →
    base q ^ k ∣ x * y → base q ^ k ∣ x
  strip p no zero x h = 1∣ x
  strip {q} {y} p no (suc k) x h with euclidsLemma x y p (∣-trans (m∣m*n (base q ^ k)) h)
  ... | inj₂ dv = ⊥-elim (no dv)
  ... | inj₁ (divides z eq) = subst (base q ^ suc k ∣_) (sym step)
    (Data.Nat.Divisibility.*-monoʳ-∣ (base q)
      (strip p no k z (*-cancelˡ-∣ (base q) (subst (base q ^ suc k ∣_)
        (trans (cong (_* y) step) (N.*-assoc (base q) z y)) h))))
    where step = trans eq (N.*-comm z (base q))

-- Local certificates are needed only at the listed primes.
combine-listed : ∀ {d qs} e → Primes qs → Unique qs →
  All (λ q → base q ^ e q ∣ d) qs → budget e qs ∣ d
combine-listed e [] [] [] = 1∣ _
combine-listed {qs = q ∷ qs} e (p ∷ ps) (ns ∷ us) (h ∷ hs) with combine-listed e ps us hs
... | divides x eq = subst (budget e (q ∷ qs) ∣_) (sym eq)
  (*-monoˡ-∣ (budget e qs) (strip p (avoid e p ps ns) (e q) x (subst (base q ^ e q ∣_) eq h)))

combine : ∀ {d qs} e → Primes qs → Unique qs →
  (∀ q → Prime (base q) → base q ^ e q ∣ d) → budget e qs ∣ d
combine e ps us local = combine-listed e ps us (Data.List.Relation.Unary.All.map (local _) ps)
