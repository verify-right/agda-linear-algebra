{-# OPTIONS --safe --without-K #-}
-- A finite good power for every rational tolerance 1/q.
module Tensor.Overhead where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; subst)

private
  twice : ∀ a → a + a ≤ 2 * a
  twice a = +-mono-≤ ≤-refl (m≤m+n a 0)

grows : ∀ a → suc a ≤ 2 ^ a
grows zero = ≤-refl
grows (suc a) = ≤-trans (+-mono-≤ (≤-trans (s≤s z≤n) (grows a)) (grows a)) (twice (2 ^ a))

private
  small : ∀ u → (suc u + suc u) + u ≤ 2 ^ suc (suc u)
  small u = ≤-trans (+-mono-≤ h (≤-trans (n≤1+n u) (≤-trans (m≤m+n (suc u) (suc u)) h)))
    (twice (2 ^ suc u))
    where
    h : suc u + suc u ≤ 2 ^ suc u
    h = ≤-trans (+-mono-≤ (grows u) (grows u)) (twice (2 ^ u))

  log-cost : ∀ t h → suc ((2 ^ t) * h) ≤ 2 ^ (t + h)
  log-cost t h = subst (suc ((2 ^ t) * h) ≤_) (sym (^-distribˡ-+-* 2 t h))
    (≤-trans (+-mono-≤ (≤-trans (s≤s z≤n) (grows t)) ≤-refl)
      (≤-trans (≤-reflexive (sym (*-suc (2 ^ t) h))) (*-monoʳ-≤ (2 ^ t) (grows h))))

-- N = 2^t, b = (t + h)d. The sizes are witnesses, not optimized choices.
good-power : ∀ d h q → ∃ λ N → ∃ λ b →
  1 ≤ N × q * b ≤ N × (suc (N * h) ^ d) ≤ 2 ^ b
good-power d h q = (2 ^ t) , ((t + h) * d) , ≤-trans (s≤s z≤n) (grows t) , rate , cost
  where
  u = q * d + h
  t = suc u + suc u
  cost : suc ((2 ^ t) * h) ^ d ≤ 2 ^ ((t + h) * d)
  cost = ≤-trans (^-monoˡ-≤ d (log-cost t h)) (≤-reflexive (^-*-assoc 2 (t + h) d))
  rate : q * ((t + h) * d) ≤ 2 ^ t
  rate = ≤-trans (≤-reflexive (trans (cong (q *_) (*-comm (t + h) d)) (sym (*-assoc q d (t + h)))))
    (≤-trans (*-mono-≤ (≤-trans (m≤m+n (q * d) h) (≤-trans (n≤1+n u) (grows u)))
      (≤-trans (+-monoʳ-≤ t (m≤n+m h (q * d))) (small u)))
      (≤-reflexive (trans (sym (^-distribˡ-+-* 2 u (suc (suc u))))
        (cong (2 ^_) (+-suc u (suc u))))))
