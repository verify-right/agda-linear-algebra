{-# OPTIONS --safe --without-K #-}
-- Reduction of a presentation modulo a scalar, computed on Z.
-- B is free of rank one and f is multiplication by 2, so coker f = ⟨e | 2e⟩ = Z/2.
-- Reducing modulo 3 adds the relation 3e: reduce 3 (coker f) = ⟨e | 3e, 2e⟩, which is the zero module
-- (gcd(2,3) = 1). The two relation rows below are read off by `refl`, as is the identity datum of the
-- isomorphism `to : reduce 3 (coker f) → coker (reduce-map 3 f)` of `Freyd.Reduction`.
module Freyd.ReductionExample where

open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Algebra.Bundles using (CommutativeRing)

ring : CommutativeRing _ _
ring = +-*-commutativeRing

open CommutativeRing ring using (semiring)
open import Matrix.Base semiring using (Matrix; I)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; Map)
open import Freyd.Cokernel semiring using (coker)
open import Freyd.Reduction ring using (reduce; reduce-map; to; from)
open Obj
open Map

A : Obj
A = obj 1 0 (λ ())

B : Obj
B = obj 1 0 (λ ())

-- multiplication by 2 on a free module of rank one
f : Map A B
f = map (λ _ _ → + 2) (λ ()) (λ ())

-- coker f = < e | 2e >, and reducing it modulo 3 adds the row 3e in front.
row-3e : ρ (reduce (+ 3) (coker f)) zero zero ≡ + 3
row-3e = refl

row-2e : ρ (reduce (+ 3) (coker f)) (suc zero) zero ≡ + 2
row-2e = refl

-- the cokernel of the reduced map carries the same two rows, bracketed the other way
inner-3e : ρ (coker (reduce-map (+ 3) f)) zero zero ≡ + 3
inner-3e = refl

inner-2e : ρ (coker (reduce-map (+ 3) f)) (suc zero) zero ≡ + 2
inner-2e = refl

-- the isomorphism between them is the identity on generators
to-datum : datum (to (+ 3) f) zero zero ≡ + 1
to-datum = refl

from-datum : datum (from (+ 3) f) zero zero ≡ + 1
from-datum = refl
