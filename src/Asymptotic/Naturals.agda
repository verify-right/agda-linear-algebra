{-# OPTIONS --safe --without-K #-}
-- A strict increase from m to m+1 doubles the mth power for m>0.
module Asymptotic.Naturals where

open import Data.Nat.Base using (ℕ; suc; zero; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)
open import Asymptotic.Rate using (Small)
import Data.Empty

private
  growth : ∀ m k → (k + m) * m ^ k ≤ m * suc m ^ k
  growth m zero = ≤-refl
  growth m (suc k) = ≤-trans
    (≤-reflexive (trans (sym (*-assoc (suc (k + m)) m (m ^ k)))
      (trans (cong (_* m ^ k) (*-comm (suc (k + m)) m)) (*-assoc m (suc (k + m)) (m ^ k)))))
    (*-monoʳ-≤ m (+-mono-≤ (^-monoˡ-≤ k (n≤1+n m)) (growth m k)))

  double : ∀ m → 2 * suc m ^ suc m ≤ suc (suc m) ^ suc m
  double m = *-cancelˡ-≤ a (≤-trans
    (≤-reflexive (trans (sym (*-assoc a 2 (a ^ a)))
      (cong (_* a ^ a) (trans (*-comm a 2) (cong (a +_) (+-identityʳ a))))))
    (growth a a))
    where a = suc m

  gap : ∀ m t → 2 ^ t * suc m ^ (suc m * t) ≤ suc (suc m) ^ (suc m * t)
  gap m t = ≤-trans (≤-reflexive (trans (cong (2 ^ t *_) (sym (^-*-assoc  a a t)))
    (sym (^-distribʳ-* t 2 (a ^ a)))))
    (≤-trans (^-monoˡ-≤ t (double m)) (≤-reflexive (^-*-assoc (suc a) a t)))
    where a = suc m

reflect : ∀ i j {f} → Small f → (∀ n → i ^ n ≤ 2 ^ f n * j ^ n) → i ≤ j
reflect i zero {f} hf h = ≤-trans (≤-reflexive (sym (^-identityʳ i)))
  (≤-trans (h 1) (≤-reflexive (*-zeroʳ (2 ^ f 1))))
reflect i (suc m) {f} hf h with hf (suc m + suc m)
... | k , e = ≮⇒≥ refute
  where
  a = suc m
  t = suc k
  n = a * t
  rate : f n < t
  rate = double-less k (f n) (*-cancelˡ-≤ a (≤-trans
    (≤-reflexive (trans (*-distribˡ-+ a (f n) (f n)) (sym (*-distribʳ-+ (f n) a a))))
    (e n (≤-trans (n≤1+n k) (m≤n*m t a)))))
    where
    double-less : ∀ t b → b + b ≤ suc t → b < suc t
    double-less t zero _ = s≤s z≤n
    double-less t (suc b) e = ≤-trans (s≤s (m≤n+m (suc b) b)) e
  refute : suc a ≤ i → Data.Empty.⊥
  refute lt = <-irrefl Relation.Binary.PropositionalEquality.refl
    (<-≤-trans (*-monoˡ-< (a ^ n) {{m^n≢0 a n}} (^-monoʳ-< 2 (s≤s (s≤s z≤n)) rate))
      (≤-trans (gap m t) (≤-trans (^-monoˡ-≤ n lt) (h n))))
