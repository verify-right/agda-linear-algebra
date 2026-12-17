{-# OPTIONS --safe --without-K #-}
-- Constructive cancellation under explicit good-power closure.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
module Tensor.Cancellation {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≤_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as E
open import Data.Product.Base using (∃; _,_) renaming (_×_ to _∧_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-congˡ; ×-homo-1; ×-assocˡ)
open import Algebra.Definitions.RawSemiring rawSemiring using (_^_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Tensor.CancellationBounds R _≤_ using (module Bounds)
open import Tensor.Overhead using (good-power; grows)

Good : Carrier → Carrier → Set p
Good x y = ∀ q → ∃ λ n → ∃ λ b →
  1 N.≤ n ∧ q N.* b N.≤ n ∧ (x ^ n) ≤ ((2 N.^ b) × (y ^ n))

module WithUnit
  (incl : ∀ {a b} → a ≈ b → a ≤ b)
  (chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c)
  (add : ∀ a {b c} → b ≤ c → (a + b) ≤ (a + c))
  (mul : ∀ a {b c} → b ≤ c → (a * b) ≤ (a * c))
  (bottom : ∀ x → 0# ≤ x)
  (natural : ∀ {i j} → (i × 1#) ≤ (j × 1#) → i N.≤ j)
  (arch : ∀ x y → ¬ (y ≤ 0#) → ∃ λ r → x ≤ (r × y))
  (close : ∀ {x y} → (∃ λ b → (x ^ 1) ≤ ((2 N.^ b) × (y ^ 1))) → Good x y → x ≤ y) where

  private
    open Bounds incl chain add mul

    more : ∀ {i j} x → i N.≤ j → (i × x) ≤ (j × x)
    more x z≤n = bottom _
    more x (s≤s h) = add x (more x h)

    finish : ∀ {x y} r → (∀ n → (x ^ n) ≤ (suc (n N.* r) × (y ^ n))) → x ≤ y
    finish {x} {y} r h = close
      (1 N.* r , chain (h 1) (more (y ^ 1) (grows (1 N.* r)))) λ q →
      let n , b , pos , rate , cost = good-power 1 r q
      in n , b , pos , rate , chain (h n) (more (y ^ n)
        (NP.≤-trans (NP.≤-reflexive (E.sym
          (NP.^-identityʳ (suc (n N.* r))))) cost))

    one : ¬ (1# ≤ 0#)
    one h = (NP.n≮n 0) (natural {1} {0} (chain (incl (×-homo-1 1#)) h))

    zero-copies : ∀ n → (n × 0#) ≈ 0#
    zero-copies zero = refl
    zero-copies (suc n) = trans (+-identityˡ _) (zero-copies n)

  cancel-mul : ∀ {x y z} → (x * z) ≤ (y * z) → ¬ (z ≤ 0#) → x ≤ y
  cancel-mul {x} {y} {z} h nz with arch 1# z nz | arch z 1# one
  ... | m , lo | r , hi = finish (m N.* r) at-power
    where
    at-power : ∀ n → (x ^ n) ≤ (suc (n N.* (m N.* r)) × (y ^ n))
    at-power zero = incl (sym (×-homo-1 1#))
    at-power (suc n) = chain (constant m r lo hi h (suc n)) (more _ (NP.m≤n⇒m≤1+n (NP.m≤m+n (m N.* r) _)))

  -- If y is below zero then the comparison forces x below zero
  -- up to double negation. The contradiction uses a concrete t = mr+1.
  zero-case : ∀ {x y z} → (∀ t → (t × x) ≤ ((t × y) + z)) → y ≤ 0# → ¬ ¬ (x ≤ 0#)
  zero-case {x} {y} {z} h hy nx with arch 1# x nx | arch z 1# one
  ... | m , lo | r , hi = NP.n≮n (m N.* r) (natural {t} {m N.* r}
    (chain (copies t lo) (chain (incl swap) (chain (copies m bound) (incl (×-assocˡ 1# m r))))))
    where
    t = suc (m N.* r)
    swap : (t × (m × x)) ≈ (m × (t × x))
    swap = trans (×-assocˡ x t m) (trans
      (×-congˡ {x = x} (NP.*-comm t m)) (sym (×-assocˡ x m t)))
    bound : (t × x) ≤ (r × 1#)
    bound = chain (h t) (chain (incl (+-comm _ _)) (chain (add z
      (chain (copies t hy) (incl (zero-copies t)))) (chain (incl (+-identityʳ _)) hi)))

  amortized-nonzero : ∀ {x y z} → ¬ (y ≤ 0#) →
    (∀ t → (t × x) ≤ ((t × y) + z)) → x ≤ y
  amortized-nonzero {x} {y} {z} ny h with arch z y ny
  ... | r , hi = finish {x} {y} r (linear {x} {y} {z} r hi h)

  amortized-weak : ∀ {x y z} → (∀ t → (t × x) ≤ ((t × y) + z)) → ¬ ¬ (x ≤ y)
  amortized-weak {x} {y} {z} h refute = refute (amortized-nonzero {x} {y} {z}
    (λ hy → zero-case {x} {y} {z} h hy (λ hx → refute (chain hx (bottom y)))) h)

  amortized : ∀ {x y z} → Dec (y ≤ 0#) → (¬ ¬ (x ≤ 0#) → x ≤ 0#) →
    (∀ t → (t × x) ≤ ((t × y) + z)) → x ≤ y
  amortized {x} {y} {z} (yes hy) stable h = chain (stable (zero-case {x} {y} {z} h hy)) (bottom y)
  amortized {x} {y} {z} (no ny) stable h = amortized-nonzero {x} {y} {z} ny h

  cancel-add : ∀ {x y z} → Dec (y ≤ 0#) → (¬ ¬ (x ≤ 0#) → x ≤ 0#) →
    (x + z) ≤ (y + z) → x ≤ y
  cancel-add {x} {y} {z} test stable h = amortized {x} {y} {z} test stable (amortize {x} {y} {z} (bottom z) h)

-- Good-power closure alone suffices when it is available.
module Closed
  (incl : ∀ {a b} → a ≈ b → a ≤ b)
  (chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c)
  (add : ∀ a {b c} → b ≤ c → (a + b) ≤ (a + c))
  (mul : ∀ a {b c} → b ≤ c → (a * b) ≤ (a * c))
  (bottom : ∀ x → 0# ≤ x)
  (natural : ∀ {i j} → (i × 1#) ≤ (j × 1#) → i N.≤ j)
  (arch : ∀ x y → ¬ (y ≤ 0#) → ∃ λ r → x ≤ (r × y))
  (close : ∀ {x y} → Good x y → x ≤ y) where

  open WithUnit incl chain add mul bottom natural arch (λ _ h → close h) public
