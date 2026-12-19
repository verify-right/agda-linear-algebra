{-# OPTIONS --safe --without-K #-}
-- diag(1, 0) over 𝔽₂ has nullity 1.
module LinearAlgebra.DiagonalNullityExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (i; o; isField; inverse; nontrivial)
open import LinearAlgebra.DiagonalNullity isField inverse nontrivial using (diag; diagonal-nullity)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)

d : Fin 2 → Fin 2
d zero = i
d (suc zero) = o

-- The single vanishing position.
pos : Fin 1 → Fin 2
pos zero = suc zero

nullity-one : Solve.nullity (diag d) ≡ 1
nullity-one = diagonal-nullity d pos (λ { {zero} {zero} _ → refl }) (λ { zero → refl })
  (λ { zero → inj₂ (λ ()) ; (suc zero) → inj₁ (zero , refl) })
