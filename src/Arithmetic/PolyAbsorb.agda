{-# OPTIONS --safe --without-K #-}
module Arithmetic.PolyAbsorb where

-- Absorption of a polynomial overhead in the √-exponent (C2 plan §7(f)(3)):
--
--   `poly-absorb`  :  16 W² ≤ r  →  (r² + 1)^W ≤ 2^r.
--
-- With H ≤ r², (H+1)^W ≤ (r²+1)^W ≤ 2^r  (`overhead-absorb`): a polynomial
-- in H of any fixed degree is dominated by 2^(√H) from the explicit threshold
-- r ≥ 16 W² on r = ⌈√H⌉.  Taking W = c·δ gives the form ((H+1)^c)^δ ≤ 2^r,
-- i.e. (H+1)^c ≤ 2^(r/δ): the overhead costs an arbitrarily small tolerance in
-- the √-exponent.
--
-- Proof.  y = ⌊√r⌋ ≥ 4W (else r < (4W)² ≤ r).  Then r²+1 ≤ (r+1)² ≤ (y+1)⁴ ≤
-- 2^(2(y+1)) since n² ≤ 2ⁿ for n ≥ 4, and 2(y+1)·W ≤ y² ≤ r.

open import Arithmetic.RatioCore using (natsqrt; n<2^n)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _+_; _*_; _^_; _≤_; _<_)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)


-- n² ≤ 2ⁿ for n ≥ 4.
sq≤2^ : ∀ k → (4 + k) * (4 + k) ≤ 2 ^ (4 + k)
sq≤2^ zero = ≤ᵇ⇒≤ 16 16 _
sq≤2^ (suc k) = ≤-trans (≤-trans (m≤m+n _ (7 + 6 * k + k * k)) (≤-reflexive (sym (e k))))
                  (≤-trans (*-monoʳ-≤ 2 (sq≤2^ k)) ≤-refl)
  where e : ∀ k → 2 * ((4 + k) * (4 + k)) ≡ (4 + suc k) * (4 + suc k) + (7 + 6 * k + k * k)
        e = solve-∀

private
  sq≤2^′ : ∀ n → 4 ≤ n → n * n ≤ 2 ^ n
  sq≤2^′ n le with m≤n⇒∃[o]m+o≡n le
  ... | k , refl = sq≤2^ k

  -- 1 ≤ y and 4W ≤ y ⇒ 2(y+1)W ≤ y².
  lin : ∀ y W → 1 ≤ y → 4 * W ≤ y → (suc y + suc y) * W ≤ y * y
  lin (suc y') W _ le = ≤-trans (≤-trans (m≤m+n _ (2 * W * y')) (≤-reflexive (sym (e y' W)))) (*-monoˡ-≤ (suc y') le)
    where
    e : ∀ y' W → 4 * W * suc y' ≡ (suc (suc y') + suc (suc y')) * W + 2 * W * y'
    e = solve-∀

-- Polynomial absorption.
poly-absorb : ∀ W r → 16 * (W * W) ≤ r → (r * r + 1) ^ W ≤ 2 ^ r
poly-absorb zero r _ = ≤-trans (s≤s z≤n) (m^n>0 2 r)
poly-absorb (suc W') r thr with natsqrt 1 r (s≤s z≤n)
... | y , lo , hi with 4 * suc W' ≤? y
...   | no ¬le = ⊥-elim (<⇒≱ hi′ thr′)
  where
  W = suc W'
  y<4W : y < 4 * W
  y<4W = ≰⇒> ¬le
  hi′ : r < 16 * (W * W)
  hi′ = <-≤-trans hi (≤-trans (≤-reflexive (*-identityʳ _)) (≤-trans (*-mono-≤ y<4W y<4W) (≤-reflexive (q W))))
    where q : ∀ W → 4 * W * (4 * W) ≡ 16 * (W * W)
          q = solve-∀
  thr′ : 16 * (W * W) ≤ r
  thr′ = thr
...   | yes le = ≤-trans (^-monoˡ-≤ W step1) (≤-trans (≤-reflexive (^-*-assoc 2 (z + z) W)) (^-monoʳ-≤ 2 step2))
  where
  W = suc W'
  z = suc y
  4≤y : 4 ≤ y
  4≤y = ≤-trans (m≤m*n 4 (suc W')) le
  4≤z : 4 ≤ z
  4≤z = ≤-trans 4≤y (n≤1+n y)
  step1 : r * r + 1 ≤ 2 ^ (z + z)
  step1 = ≤-trans (≤-trans (≤-trans (m≤m+n (r * r + 1) (r + r)) (≤-reflexive (sym (e r))))
            (*-mono-≤ a a)) (≤-trans (*-mono-≤ sq sq) (≤-reflexive (sym (^-distribˡ-+-* 2 z z))))
    where
    a : suc r ≤ z * z
    a = ≤-trans hi (≤-reflexive (*-identityʳ _))
    sq : z * z ≤ 2 ^ z
    sq = sq≤2^′ z 4≤z
    e : ∀ r → suc r * suc r ≡ r * r + 1 + (r + r)
    e = solve-∀
  step2 : (z + z) * W ≤ r
  step2 = ≤-trans (lin y W (≤-trans (s≤s z≤n) 4≤y) le) (≤-trans (≤-reflexive (sym (*-identityʳ (y * y)))) lo)

-- Overhead (H+1)^W ≤ 2^r for H ≤ r², r ≥ 16 W².
overhead-absorb : ∀ W r H → 16 * (W * W) ≤ r → H ≤ r * r → (H + 1) ^ W ≤ 2 ^ r
overhead-absorb W r H thr H≤ = ≤-trans (^-monoˡ-≤ W (+-monoˡ-≤ 1 H≤)) (poly-absorb W r thr)
