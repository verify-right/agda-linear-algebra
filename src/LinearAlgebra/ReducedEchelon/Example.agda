{-# OPTIONS --safe --without-K #-}
module LinearAlgebra.ReducedEchelon.Example where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (pivot; free; [])
open import LinearAlgebra.ReducedEchelon.Existence isField nontrivial _≟_ inverse using (form)
open import LinearAlgebra.ReducedEchelon.Finite isField inverse nontrivial using (same-space)
open import Function.Bundles using (module Equivalence)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors)

line : Fin 1 → Fin 2 → F
line _ _ = i

redundant : Fin 3 → Fin 2 → F
redundant zero _ = o
redundant (suc _) _ = i

rightmost : form redundant ≡ (1 , free (i ∷ []) (pivot []))
rightmost = refl

remove-duplicates : Factors redundant line
remove-duplicates = proj₁ (Equivalence.from (same-space redundant line) refl)

no-rows : form (λ (_ : Fin 3) (_ : Fin 2) → o) ≡ (0 , free [] (free [] []))
no-rows = refl

empty-width : form (λ (_ : Fin 3) (_ : Fin 0) → i) ≡ (0 , [])
empty-width = refl
