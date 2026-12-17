{-# OPTIONS --safe --without-K #-}
-- Use the same auxiliary element at each step. This applies to
-- addition and multiplication without any cancellation axiom.
open import Algebra.Bundles using (CommutativeMonoid)
open import Relation.Binary.Core using (Rel)
module Tensor.Catalyst {c ℓ p} (M : CommutativeMonoid c ℓ)
  (_≤_ : Rel (CommutativeMonoid.Carrier M) p) where

open CommutativeMonoid M
open import Data.Nat.Base using (ℕ; suc; zero)
open import Algebra.Definitions.RawMonoid rawMonoid using (_×_)

module Iterate
  (incl : ∀ {a b} → a ≈ b → a ≤ b)
  (chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c)
  (mono : ∀ a {b c} → b ≤ c → (a ∙ b) ≤ (a ∙ c)) where

  private
    swap : ∀ x y z → x ∙ (y ∙ z) ≈ y ∙ (x ∙ z)
    swap x y z = trans (sym (assoc x y z)) (trans (∙-cong (comm x y) refl) (assoc y x z))

  repeat : ∀ {x y z} → (x ∙ z) ≤ (y ∙ z) → ∀ n → ((n × x) ∙ z) ≤ ((n × y) ∙ z)
  repeat h zero = incl refl
  repeat {x} {y} {z} h (suc n) = chain (incl (assoc x (n × x) z))
    (chain (mono x (repeat h n)) (chain (incl (swap x (n × y) z))
      (chain (mono (n × y) h) (incl (trans (swap (n × y) y z) (sym (assoc y (n × y) z)))))))
