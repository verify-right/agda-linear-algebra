{-# OPTIONS --safe --without-K #-}

module LinearAlgebra.BivariantRankF2 where

open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Freyd.F2 using (i; o; isField; inverse; nontrivial)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Freyd.Presentation (CommutativeRing.semiring Field) using (Obj; obj; Map; map; idM; _∘_)
open import LinearAlgebra.BivariantRank isField inverse nontrivial using (mapRank; induced; composition-rank)

private
  line plane : Obj
  line = obj 1 0 (λ ())
  plane = obj 2 0 (λ ())

  include : Map line plane
  include = map (λ { _ zero → i ; _ (suc zero) → o }) (λ ()) (λ ())

  identity = idM plane

image-rank : mapRank (identity ∘ include) ≡ 1
image-rank = refl

quotient-rank : mapRank (induced include identity) ≡ 1
quotient-rank = refl

decomposition : mapRank identity ≡ 2
decomposition = composition-rank include identity
