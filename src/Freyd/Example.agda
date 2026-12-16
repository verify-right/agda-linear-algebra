{-# OPTIONS --safe --without-K #-}
-- Z/6 → Z/4 over ℤ: multiplication by 2 is a well-defined homomorphism since 6·2 = 3·4.
module Freyd.Example where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (refl)

R = +-*-commutativeRing
open import Freyd.Presentation (CommutativeRing.semiring R)
open import Freyd.Cokernel (CommutativeRing.semiring R)

Z6 Z4 : Obj
Z6 = obj 1 1 (λ _ _ → + 6)
Z4 = obj 1 1 (λ _ _ → + 4)

times2 : Map Z6 Z4
times2 = map (λ _ _ → + 2) (λ _ _ → + 3) (λ _ _ → refl)

-- Its cokernel Z/4 / 2 = Z/2 is presented by the relations (4, 2).
coker-times2 : Obj
coker-times2 = coker times2
