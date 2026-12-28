{-# OPTIONS --safe --without-K #-}
-- Paired content over ℤ: gcd(4,6) = 2 and gcd(3,9) = 3 give the Bézout gcd 6 of the products.
module Arithmetic.PairedContentExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.PairedContent +-*-commutativeRing

a : Fin 2 → ℤ
a zero = + 4
a (suc zero) = + 6

b : Fin 2 → ℤ
b zero = + 3
b (suc zero) = + 9

-- 2 = (−1)·4 + 1·6 and 3 = 1·3 + 0·9.
gcd-a : BezoutGcd (+ 2) a
gcd-a = record
  { divides = λ { zero → + 2 , refl; (suc zero) → + 3 , refl }
  ; coeff = λ { zero → - + 1; (suc zero) → + 1 }
  ; combo = refl
  }

gcd-b : BezoutGcd (+ 3) b
gcd-b = record
  { divides = λ { zero → + 1 , refl; (suc zero) → + 3 , refl }
  ; coeff = λ { zero → + 1; (suc zero) → + 0 }
  ; combo = refl
  }

-- 6 is a Bézout gcd of {4·3, 4·9, 6·3, 6·9}.
gcd-products : BezoutGcd₂ (+ 2 Data.Integer.Base.* + 3) (λ r s → a r Data.Integer.Base.* b s)
gcd-products = bezout-product gcd-a gcd-b

-- A·diag(w)·Bᵗ for A = (1 2), B = (3 4), w = (5, 6) is 1·5·3 + 2·6·4 = 63.
A B : Fin 1 → Fin 2 → ℤ
A _ zero = + 1
A _ (suc zero) = + 2
B _ zero = + 3
B _ (suc zero) = + 4

w : Fin 2 → ℤ
w zero = + 5
w (suc zero) = + 6

weighted-value : weighted A B w zero zero ≡ + 63
weighted-value = refl
