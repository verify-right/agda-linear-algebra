{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Freyd.Homology {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring)
open import Freyd.Presentation semiring using (Obj; Map; _∘_; _≈P_)
open import Freyd.Cokernel semiring using (zeroMap; coker)
open import Freyd.RingBridge R using (kills)
open import Freyd.Kernel R using (WeakKernel; kernel; inclusion; module Lift)
open import Data.Product.Base using (proj₁; proj₂)

module CyclesAndBoundaries (WK : WeakKernel) {X Y Z : Obj}
  (incoming : Map X Y) (outgoing : Map Y Z)
  (d² : (outgoing ∘ incoming) ≈P zeroMap X Z) where

  cycles : Obj
  cycles = kernel WK outgoing

  private
    zero-composite = kills incoming outgoing d²
    module Boundary = Lift WK outgoing incoming (proj₁ zero-composite) (proj₂ zero-composite)

  boundary : Map X cycles
  boundary = Boundary.lift

  boundary-inclusion : (inclusion WK outgoing ∘ boundary) ≈P incoming
  boundary-inclusion = Boundary.lift-factors

  homology : Obj
  homology = coker boundary
