{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Freyd.HomologyPresentation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring)
open import Matrix.Base semiring using (Matrix)
open import Freyd.Presentation semiring using (Obj; Map; _∘_; _≈P_)
open Obj
open Map
open import Freyd.Cokernel semiring using (zeroMap)
open import Freyd.RingBridge R using (kills)
open import Freyd.Kernel R using (WeakKernel; inclusion; module Lift)
open import Freyd.Homology R using (module CyclesAndBoundaries)
open import Freyd.RelativeImage R using (Through)
open import Freyd.RelativeQuotient R using (module Compare)
open import Data.Product.Base using (proj₁; proj₂)
open import Function.Bundles using (_⇔_)

module Present (wk : WeakKernel) {X Y Z : Obj} (f : Map X Y) (g : Map Y Z)
  (d² : (g ∘ f) ≈P zeroMap X Z) where
  private
    module H = CyclesAndBoundaries wk f g d²
    z = kills f g d²
    module L = Lift wk g f (proj₁ z) (proj₂ z)
    module C = Compare wk (ρ Y) (datum (inclusion wk g)) (datum H.boundary) (datum f) L.TX
  open C public using (alternative)

  homology-relations : ∀ {p} (U : Matrix p (gen H.cycles)) →
    Through (ρ H.homology) U ⇔ Through alternative U
  homology-relations = C.same-relations
