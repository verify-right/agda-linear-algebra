{-# OPTIONS --safe --without-K #-}
-- A degree-2 map with one branch point: over `false` one point with e = 2, over `true` two points with e = 1.
-- For D = 3·false − true: degree D = 2 and degree φ*D = 4.
module Algebra.DivisorExample where

open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as Bool
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Product.Base using (_,_)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.DivisorPullback (_≟_ {3}) Bool._≟_
import Algebra.Divisor as Div

φ : Fin 3 → Bool
φ zero = false
φ (suc _) = true

M : FiniteMap
M = record
  { φ = φ
  ; fibre = λ { false → zero ∷ [] ; true → suc zero ∷ suc (suc zero) ∷ [] }
  ; over = λ { false → refl ∷ [] ; true → refl ∷ refl ∷ [] }
  ; complete = λ { zero → here refl ; (suc zero) → here refl ; (suc (suc zero)) → there (here refl) }
  ; unique = λ { false → [] ∷ [] ; true → ((λ ()) ∷ []) ∷ [] ∷ [] }
  }

e : Fin 3 → _
e zero = 2
e (suc _) = 1

open Pullback M e
open Degree (λ _ → 1) 2 (λ { false → refl ; true → refl })

D : Div.Divisor Bool._≟_
D = (false , + 3) ∷ (true , -[1+ 0 ]) ∷ []

degree-D : Div.degree Bool._≟_ D ≡ + 2
degree-D = refl

degree-φ*D : Div.degree (_≟_ {3}) (pullback D) ≡ + 4
degree-φ*D = degree-pullback-residue D
