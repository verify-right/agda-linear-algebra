{-# OPTIONS --safe --without-K #-}
module Integer.HomologyFactors where

import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
private
  R = Z.+-*-commutativeRing
  S = CommutativeRing.semiring R
open import Matrix.Base S
open import Freyd.Presentation S using (Obj; Map; _∘_; _≈P_)
open import Freyd.Cokernel S using (zeroMap)
open import Freyd.Homology R using (module CyclesAndBoundaries)
open import Freyd.HomologyPresentation R using (module Present)
open import Freyd.RelativeImage R using (Through)
open import Integer.WeakKernel using (integerWeakKernel)
open import Integer.Smith using (Result)
open import Integer.SmithPrefix using (factor)
open import Integer.PresentationFactors using (same-factors)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_)

by-relations : ∀ {m n p} {A : Matrix m n} {B : Matrix p n} →
  (∀ {k} (U : Matrix k n) → Through A U ⇔ Through B U) →
  (r : Result A) (t : Result B) → ∀ i → factor (Result.normal r) i ≡ factor (Result.normal t) i
by-relations {A = A} {B} h r t = same-factors r t
  (Equivalence.from (h B) (I , ·-identityˡ B)) (Equivalence.to (h A) (I , ·-identityˡ A))

module Compare {X Y Z : Obj} (f : Map X Y) (g : Map Y Z)
  (d² : (g ∘ f) ≈P zeroMap X Z) where
  private
    module H = CyclesAndBoundaries integerWeakKernel f g d²
    module P = Present integerWeakKernel f g d²

  homology-factors : (r : Result (Obj.ρ H.homology)) (t : Result P.alternative) →
    ∀ i → factor (Result.normal r) i ≡ factor (Result.normal t) i
  homology-factors = by-relations {A = Obj.ρ H.homology} {B = P.alternative} P.homology-relations
