{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
import Asymptotic.Order
module Asymptotic.Preorder {c ℓ p} (R : CommutativeSemiring c ℓ)
  {_≼_ : Rel (CommutativeSemiring.Carrier R) p}
  (O : Asymptotic.Order.Compatible R _≼_) where

open CommutativeSemiring R hiding (zero)
open Asymptotic.Order R
open Operations O
open import Data.Nat.Base as N using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Algebra.Properties.Semiring.Mult semiring using
  (_×_; ×-homo-1; ×-assocˡ; ×-congˡ; ×-congʳ; ×-comm-*)
open import Algebra.Properties.CommutativeMonoid.Mult +-commutativeMonoid using (×-distrib-+)
open import Algebra.Properties.CommutativeSemiring.Exp R using (_^_; ^-distrib-*)
open import Asymptotic.Selection using (Schedule; schedule)
import Asymptotic.Rate as Rate
import Relation.Binary.PropositionalEquality as E

infix 4 _≲_
_≲_ : Rel Carrier p
x ≲ y = Schedule (Block x y)

lift : ∀ {x y} → x ≼ y → x ≲ y
lift {x} {y} h = schedule (λ _ → 0) Rate.zero-rate λ n →
  chain (power n h) (incl (sym (×-homo-1 (y ^ n))))

compose : ∀ {x y z} → x ≲ y → y ≲ z → x ≲ z
compose {z = z} (schedule f hf h) (schedule g hg k) =
  schedule (λ n → f n N.+ g n) (Rate.plus hf hg) λ n →
    chain (h n) (chain (copies (2 N.^ f n) (k n))
      (incl (trans (×-assocˡ (z ^ n) (2 N.^ f n) (2 N.^ g n))
        (×-congˡ {x = z ^ n} (E.sym (NP.^-distribˡ-+-* 2 (f n) (g n)))))))

multiply : ∀ z {x y} → x ≲ y → (z * x) ≲ (z * y)
multiply z {x} {y} (schedule f hf h) = schedule f hf λ n →
  move (^-distrib-* z x n) (mul (z ^ n) (h n))
    (trans (×-comm-* (2 N.^ f n) (z ^ n) (y ^ n))
      (×-congʳ (2 N.^ f n) (sym (^-distrib-* z y n))))

private
  -- Expand one factor, retaining a common budget across the two branches.
  expand : ∀ z x i j →
    x ^ i * (z + x) ^ suc j ≈ z * (x ^ i * (z + x) ^ j) + x ^ suc i * (z + x) ^ j
  expand z x i j = trans (sym (*-assoc a (z + x) b))
    (trans (*-cong (*-comm a (z + x)) refl)
      (trans (*-assoc (z + x) a b)
        (trans (distribʳ (a * b) z x) (+-cong refl (sym (*-assoc x a b))))))
    where
    a = x ^ i
    b = (z + x) ^ j

  extend : ∀ z x y m j i →
    (∀ k → k N.≤ j → (x ^ (k N.+ i)) ≼ (m × (y ^ (k N.+ i)))) →
    (x ^ i * (z + x) ^ j) ≼ (m × (y ^ i * (z + y) ^ j))
  extend z x y m zero i e = move (*-identityʳ _) (e 0 z≤n) (×-congʳ m (sym (*-identityʳ _)))
  extend z x y m (suc j) i e = move (expand z x i j)
    (both (mul z (extend z x y m j i (λ k le → e k (NP.m≤n⇒m≤1+n le))))
      (extend z x y m j (suc i) step))
    (trans (+-cong (×-comm-* m z _) refl)
      (trans (sym (×-distrib-+ _ _ m)) (×-congʳ m (sym (expand z y i j)))))
    where
    step : ∀ k → k N.≤ j → (x ^ (k N.+ suc i)) ≼ (m × (y ^ (k N.+ suc i)))
    step k le rewrite NP.+-suc k i = e (suc k) (s≤s le)

addition : ∀ z {x y} → x ≲ y → (z + x) ≲ (z + y)
addition z {x} {y} (schedule f hf h) = schedule (Rate.peak f) (Rate.peak-small hf) run
  where
  run : ∀ n → Block (z + x) (z + y) n (Rate.peak f n)
  run n = move (sym (*-identityˡ _)) (extend z x y m n 0 step) (×-congʳ m (*-identityˡ _))
    where
    m = 2 N.^ Rate.peak f n
    step : ∀ k → k N.≤ n → (x ^ (k N.+ 0)) ≼ (m × (y ^ (k N.+ 0)))
    step k le rewrite NP.+-identityʳ k = chain (h k) (more (y ^ k) (NP.^-monoʳ-≤ 2 (Rate.covers f le)))

compatible : Compatible _≲_
compatible = record
  { incl = λ e → lift (incl e) ; chain = compose ; add = addition
  ; mul = multiply ; bottom = λ a → lift (bottom a) }
