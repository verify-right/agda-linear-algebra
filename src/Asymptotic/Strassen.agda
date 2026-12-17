{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
import Asymptotic.Order
module Asymptotic.Strassen {c ℓ p} (R : CommutativeSemiring c ℓ)
  {_≼_ : Rel (CommutativeSemiring.Carrier R) p}
  (S : Asymptotic.Order.Strassen R _≼_) where

open CommutativeSemiring R hiding (zero)
open Asymptotic.Order R
private
  O = Strassen.compatible S
  module A = Operations O
open import Asymptotic.Preorder R O using (_≲_; compatible; lift)
open import Asymptotic.Selection using (schedule)
import Asymptotic.Naturals as Naturals
import Data.Nat.Base as N
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (¬_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-assocˡ; ×-congʳ)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)

reflect : ∀ {i j} → (i × 1#) ≲ (j × 1#) → i N.≤ j
reflect {i} {j} (schedule f hf h) = Naturals.reflect i j hf λ n →
  Strassen.natural S {i N.^ n} {(2 N.^ f n) N.* (j N.^ n)}
    (A.move (sym (cast-power i n)) (h n) (trans (×-congʳ (2 N.^ f n) (cast-power j n))
      (×-assocˡ 1# (2 N.^ f n) (j N.^ n))))

zero-reflect : ∀ {a} → a ≲ 0# → a ≼ 0#
zero-reflect {a} (schedule f hf h) = A.move (sym (*-identityʳ a)) (h 1)
  (trans (×-congʳ (2 N.^ f 1) (*-identityʳ 0#)) (zeros (2 N.^ f 1)))
  where
  zeros : ∀ n → (n × 0#) ≈ 0#
  zeros N.zero = refl
  zeros (N.suc n) = trans (+-identityˡ _) (zeros n)

dominate : ∀ a b → ¬ (b ≲ 0#) → ∃ λ r → a ≲ (r × b)
dominate a b nz with Strassen.arch S a b (λ e → nz (lift e))
... | r , h = r , lift h

asymptotic : Strassen _≲_
asymptotic = record { compatible = compatible ; natural = reflect ; arch = dominate }
