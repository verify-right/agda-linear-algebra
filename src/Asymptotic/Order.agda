{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Asymptotic.Order {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_)
open import Data.Nat.Base as N using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_)
open import Algebra.Properties.Semiring.Mult semiring using
  (_×_; ×-assocˡ; ×-comm-*; ×-assoc-*; ×-homo-1; ×-congˡ; ×-congʳ; ×1-homo-*)
open import Algebra.Properties.CommutativeSemiring.Exp R using (_^_; ^-homo-*; ^-distrib-*; ^-assocʳ)
import Relation.Binary.PropositionalEquality as E

record Compatible {p} (_≼_ : Rel Carrier p) : Set (c ⊔ ℓ ⊔ p) where
  field
    incl : ∀ {a b} → a ≈ b → a ≼ b
    chain : ∀ {a b d} → a ≼ b → b ≼ d → a ≼ d
    add : ∀ a {b d} → b ≼ d → (a + b) ≼ (a + d)
    mul : ∀ a {b d} → b ≼ d → (a * b) ≼ (a * d)
    bottom : ∀ a → 0# ≼ a

record Strassen {p} (_≼_ : Rel Carrier p) : Set (c ⊔ ℓ ⊔ p) where
  field
    compatible : Compatible _≼_
    natural : ∀ {i j} → (i × 1#) ≼ (j × 1#) → i N.≤ j
    arch : ∀ a b → ¬ (b ≼ 0#) → ∃ λ r → a ≼ (r × b)

-- Iterated natural copies agree with multiplication by the natural cast.
copies-product : ∀ m n x y → (m × x) * (n × y) ≈ (m N.* n) × (x * y)
copies-product m n x y = trans (×-assoc-* m x (n × y))
  (trans (×-congʳ m (×-comm-* n x y)) (×-assocˡ (x * y) m n))

copies-power : ∀ m x n → (m × x) ^ n ≈ (m N.^ n) × (x ^ n)
copies-power m x zero = sym (×-homo-1 _)
copies-power m x (suc n) = trans (*-cong refl (copies-power m x n))
  (copies-product m (m N.^ n) x (x ^ n))

cast-power : ∀ m n → (m × 1#) ^ n ≈ (m N.^ n) × 1#
cast-power m zero = sym (×-homo-1 _)
cast-power m (suc n) = trans (*-cong refl (cast-power m n)) (sym (×1-homo-* m (m N.^ n)))

module Operations {p} {_≼_ : Rel Carrier p} (O : Compatible _≼_) where
  open Compatible O public

  move : ∀ {a b d e} → a ≈ b → b ≼ d → d ≈ e → a ≼ e
  move l h r = chain (incl l) (chain h (incl r))

  both : ∀ {a b x y} → a ≼ b → x ≼ y → (a + x) ≼ (b + y)
  both {a} {b} {x} {y} h g = chain (add a g) (move (+-comm a y) (add y h) (+-comm y b))

  times : ∀ {a b x y} → a ≼ b → x ≼ y → (a * x) ≼ (b * y)
  times {a} {b} {x} {y} h g = chain (mul a g) (move (*-comm a y) (mul y h) (*-comm y b))

  copies : ∀ m {a b} → a ≼ b → (m × a) ≼ (m × b)
  copies zero h = incl refl
  copies (suc m) h = both h (copies m h)

  more : ∀ {i j} x → i N.≤ j → (i × x) ≼ (j × x)
  more x z≤n = bottom _
  more x (s≤s h) = add x (more x h)

  power : ∀ n {x y} → x ≼ y → (x ^ n) ≼ (y ^ n)
  power zero h = incl refl
  power (suc n) h = times h (power n h)

  Block : Carrier → Carrier → ℕ → ℕ → Set p
  Block x y n b = (x ^ n) ≼ ((2 N.^ b) × (y ^ n))

  join : ∀ {x y n m b d} → Block x y n b → Block x y m d → Block x y (n N.+ m) (b N.+ d)
  join {x} {y} {n} {m} {b} {d} h g = move (^-homo-* x n m) (times h g)
    (trans (copies-product (2 N.^ b) (2 N.^ d) (y ^ n) (y ^ m))
      (trans (×-congʳ ((2 N.^ b) N.* (2 N.^ d)) (sym (^-homo-* y n m)))
        (×-congˡ {x = y ^ (n N.+ m)} (E.sym (NP.^-distribˡ-+-* 2 b d)))))
