{-# OPTIONS --safe --without-K #-}
-- Sums and products over ranges of naturals, Σ_{j<n} f j and ∏_{j<n} f j,
-- in a semiring. Recursion on n peels off the first term, so shifting
-- the index (f ↦ f ∘ suc) is definitional. `sum-last` splits off the last
-- term; with it, `sum` satisfies the rules of `Algebra.BoundedSum`, which give
-- congruence, additivity, splitting and exchange of two sums.
open import Algebra.Bundles using (Semiring)
module Algebra.RangeSum {c ℓ} (R : Semiring c ℓ) where

open Semiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Algebra.Properties.Semiring.Mult R using (_×_)
open import Algebra.BoundedSum using (IsSum; module CommutativeLaws)

sum product : ℕ → (ℕ → Carrier) → Carrier
sum zero f = 0#
sum (suc n) f = f 0 + sum n (λ j → f (suc j))
product zero f = 1#
product (suc n) f = f 0 * product n (λ j → f (suc j))

sum-last : ∀ n f → sum (suc n) f ≈ sum n f + f n
sum-last zero f = trans (+-identityʳ _) (sym (+-identityˡ _))
sum-last (suc n) f = trans (+-congˡ (sum-last n _)) (sym (+-assoc _ _ _))

-- The laws that follow from the computation rules alone.
sum-rules : IsSum +-monoid sum
sum-rules = record { at-zero = λ f → refl ; at-suc = sum-last }

private module Sum = CommutativeLaws +-commutativeMonoid sum-rules
open Sum public using () renaming (∙-homo to sum-+; split to sum-split; swap to sum-swap)

sum-zero : ∀ n → sum n (λ _ → 0#) ≈ 0#
sum-zero n = Sum.vanishes n (λ _ _ → refl)

sum-cong : ∀ n {f g} → (∀ j → f j ≈ g j) → sum n f ≈ sum n g
sum-cong n h = Sum.cong n (λ j _ → h j)

product-cong : ∀ n {f g} → (∀ j → f j ≈ g j) → product n f ≈ product n g
product-cong zero h = refl
product-cong (suc n) h = *-cong (h 0) (product-cong n (λ j → h (suc j)))

-- x · Σ f = Σ x·f and (Σ f) · x = Σ f·x.
sum-scaleˡ : ∀ n x f → sum n (λ j → x * f j) ≈ x * sum n f
sum-scaleˡ zero x f = sym (zeroʳ x)
sum-scaleˡ (suc n) x f = trans (+-congˡ (sum-scaleˡ n x _)) (sym (distribˡ x _ _))

sum-scaleʳ : ∀ n x f → sum n (λ j → f j * x) ≈ sum n f * x
sum-scaleʳ zero x f = sym (zeroˡ x)
sum-scaleʳ (suc n) x f = trans (+-congˡ (sum-scaleʳ n x _)) (sym (distribʳ x _ _))

sum-const : ∀ n x → sum n (λ _ → x) ≈ n × x
sum-const zero x = refl
sum-const (suc n) x = +-congˡ (sum-const n x)
