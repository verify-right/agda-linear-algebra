{-# OPTIONS --safe --without-K #-}

module LinearAlgebra.ConditionalInformationF2 where

open import Data.Fin.Base using (Fin; zero; suc)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import LinearAlgebra.ConditionalMutualInformation isField inverse nontrivial using (information)

private
  first second : Fin 1 → Fin 2 → F
  first _ zero = i
  first _ (suc zero) = o
  second _ zero = o
  second _ (suc zero) = i

  no-observation : Fin 0 → Fin 2 → F
  no-observation ()

distinct-coordinates : information first second no-observation ≡ 0
distinct-coordinates = refl

repeated-coordinate : information first first no-observation ≡ 1
repeated-coordinate = refl

condition-on-coordinate : information first first first ≡ 0
condition-on-coordinate = refl

open import Data.Product.Base using (proj₁)
open import LinearAlgebra.ConditionalGluing isField inverse nontrivial using (glue)

private
  x y : Fin 2 → F
  x zero = i
  x (suc zero) = o
  y zero = o
  y (suc zero) = i

  joint : Fin 2 → F
  joint = proj₁ (glue first second no-observation distinct-coordinates x y (λ ()))

glued-first-coordinate : joint zero ≡ i
glued-first-coordinate = refl

glued-second-coordinate : joint (suc zero) ≡ i
glued-second-coordinate = refl
