{-# OPTIONS --safe --without-K #-}
-- Finite witnesses for cancellation. No order closure or spectrum is assumed.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
module Tensor.CancellationBounds {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≤_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Algebra.Properties.Semiring.Mult semiring using
  (_×_; ×-homo-1; ×-homo-+; ×-assocˡ; ×-assoc-*; ×-comm-*; ×-congˡ)
open import Algebra.Definitions.RawSemiring rawSemiring using (_^_)
import Tensor.Catalyst

module Bounds
  (incl : ∀ {a b} → a ≈ b → a ≤ b)
  (chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c)
  (add : ∀ a {b c} → b ≤ c → (a + b) ≤ (a + c))
  (mul : ∀ a {b c} → b ≤ c → (a * b) ≤ (a * c)) where

  private
    module A = Tensor.Catalyst.Iterate +-commutativeMonoid _≤_ incl chain add
    module M = Tensor.Catalyst.Iterate *-commutativeMonoid _≤_ incl chain mul

    copies : ∀ n {a b} → a ≤ b → (n × a) ≤ (n × b)
    copies zero h = incl refl
    copies (suc n) {a} {b} h = chain (add a (copies n h))
      (chain (incl (+-comm _ _)) (chain (add (n × b) h) (incl (+-comm _ _))))

  constant : ∀ {x y z} m r → 1# ≤ (m × z) → z ≤ (r × 1#) →
    (x * z) ≤ (y * z) → ∀ n → (x ^ n) ≤ ((m N.* r) × (y ^ n))
  constant {x} {y} {z} m r lo hi h n =
    chain (incl (sym (*-identityʳ _))) (chain (mul (x ^ n) lo)
      (chain (incl (×-comm-* m _ z)) (chain (copies m (M.repeat h n))
        (chain (copies m (mul (y ^ n) hi))
          (chain (incl (×-cong m (×-comm-* r (y ^ n) 1#)))
            (chain (incl (×-cong m (×-cong r (*-identityʳ _)))) (incl (×-assocˡ _ m r))))))))
    where
    open import Algebra.Properties.Semiring.Mult semiring using () renaming (×-congʳ to ×-cong)

  amortize : ∀ {x y z} → 0# ≤ z → (x + z) ≤ (y + z) → ∀ n → (n × x) ≤ ((n × y) + z)
  amortize {x} lo h n = chain (incl (sym (+-identityʳ _))) (chain (add (n × x) lo) (A.repeat h n))

  -- Reuse the additive comparison at the current number of copies.
  -- Each further power costs r more copies. This avoids cancelling r+1.
  linear : ∀ {x y z} r → z ≤ (r × y) → (∀ t → (t × x) ≤ ((t × y) + z)) →
    ∀ n → (x ^ n) ≤ (suc (n N.* r) × (y ^ n))
  linear r hi h zero = incl (sym (×-homo-1 1#))
  linear {x} {y} {z} r hi h (suc n) =
    chain (mul x (linear r hi h n))
      (chain (incl (trans (×-comm-* t x (y ^ n)) (sym (×-assoc-* t x (y ^ n)))))
        (chain (incl (*-comm _ _)) (chain (mul (y ^ n) step)
          (incl (trans (×-comm-* (r N.+ t) (y ^ n) y)
            (trans (×-congʳ (r N.+ t) (*-comm (y ^ n) y)) (×-congˡ {x = y ^ suc n} (NP.+-suc r (n N.* r)))))))))
    where
    open import Algebra.Properties.Semiring.Mult semiring using (×-congʳ)
    t = suc (n N.* r)
    step : (t × x) ≤ ((r N.+ t) × y)
    step = chain (h t) (chain (add (t × y) hi)
      (incl (trans (+-comm _ _) (sym (×-homo-+ y r t)))))
