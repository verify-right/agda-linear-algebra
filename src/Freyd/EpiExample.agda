{-# OPTIONS --safe --without-K #-}
-- The colift along a split epimorphism, computed over ℤ.
-- f : ⟨e | ⟩ → ⟨e | 2e⟩ is the quotient ℤ → ℤ/2 (datum the identity), split by S = I and relator T = 0.
-- τ : ⟨e | ⟩ → ⟨e | 2e⟩ is the same map, and it annihilates what f annihilates (same datum, same relations), so
-- `Freyd.Epi.Colift` produces u : ℤ/2 → ℤ/2 with u ∘ f ≈P τ. Its datum is the identity, read off by `refl`.
module Freyd.EpiExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

ring : CommutativeRing _ _
ring = +-*-commutativeRing

open CommutativeRing ring using (semiring)
open import Matrix.Base semiring using (Matrix; I; _·_; _≋_; ≋-sym; ≋-trans; ·-identityˡ)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _⊞_; ⊞-cong)
open import Freyd.RingBridge ring using (zero-·)
open import Freyd.Epi ring using (Split; split; Kills; module Colift)
open Obj
open Map

free : Obj
free = obj 1 0 (λ ())

half : Obj
half = obj 1 1 (λ _ _ → + 2)

quot : Map free half
quot = map I (λ ()) (λ ())

split-quot : Split quot
split-quot = split I (λ _ _ → + 0)
  (≋-sym (≋-trans (⊞-cong (·-identityˡ I) (zero-· (ρ half))) (λ _ _ → CommutativeRing.+-identityʳ ring _)))

kills-quot : Kills quot quot
kills-quot _ h = h

u : Map half half
u = Colift.colift quot split-quot quot kills-quot

u-datum : datum u zero zero ≡ + 1
u-datum = refl
