{-# OPTIONS --safe --without-K #-}
-- A monoid homomorphism h commutes with multiples: h (n × x) ≈ n × h x. For a multiplicative monoid this is
-- h (x ^ n) ≈ h x ^ n, since the standard library defines x ^ n as n × x there.
open import Algebra.Bundles using (Monoid)
module Algebra.MultipleHomomorphism {a ℓ₁ b ℓ₂} (M : Monoid a ℓ₁) (N : Monoid b ℓ₂)
  (open Monoid M using () renaming (Carrier to A; _∙_ to _∙ᴹ_; ε to εᴹ))
  (open Monoid N) (h : A → Carrier)
  (h-∙ : ∀ x y → h (x ∙ᴹ y) ≈ h x ∙ h y) (h-ε : h εᴹ ≈ ε) where

open import Data.Nat.Base using (zero; suc)
open import Algebra.Properties.Monoid.Mult M using () renaming (_×_ to _×ᴹ_)
open import Algebra.Properties.Monoid.Mult N using (_×_)

×-hom : ∀ n x → h (n ×ᴹ x) ≈ n × h x
×-hom zero x = h-ε
×-hom (suc n) x = trans (h-∙ x (n ×ᴹ x)) (∙-congˡ (×-hom n x))
