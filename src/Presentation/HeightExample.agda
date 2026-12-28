{-# OPTIONS --safe --without-K #-}
-- Computed height certificates.
--
-- The expression (3 · 4 + (−5)) · (7 + 2) evaluates to 63 and the static bound is (3·4 + 5)·(7+2) = 153.
-- The bound is not tight: cancellation inside a sum is invisible to a height calculus, which is the point
-- — the certificate is a worst case valid for every intermediate value.
module Presentation.HeightExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HeightCalculus using (Expr; lit; neg; _⊞_; _⊠_; Σ[_]; eval; height; dot)

e : Expr
e = ((lit (+ 3) ⊠ lit (+ 4)) ⊞ neg (lit (+ 5))) ⊠ (lit (+ 7) ⊞ lit (+ 2))

value : eval e ≡ + 63
value = refl

bound : height e ≡ 153
bound = refl

-- A sum whose terms cancel: the value is 0, the certificate is 20.
cancelling : Expr
cancelling = Σ[ lit (+ 10) ∷ neg (lit (+ 10)) ∷ [] ]

cancel-value : eval cancelling ≡ + 0
cancel-value = refl

cancel-bound : height cancelling ≡ 20
cancel-bound = refl

-- A dot product of length three.
dot-value : dot (+ 1 ∷ + 2 ∷ + 3 ∷ []) (+ 4 ∷ -[1+ 0 ] ∷ + 2 ∷ []) ≡ + 8
dot-value = refl
