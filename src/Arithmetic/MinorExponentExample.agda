{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.MinorExponent`.
--
-- Take c = 2, s = 5, R = 3, j = 1 (so j ≤ R), and multiplier x = 7.
-- The bound exponent is c(s−R) = 2·2 = 4 and the numerator's own
-- exponent is c(s−j) = 2·4 = 8, so 2^4 = 16 divides 2^8·7 = 1792, with
-- quotient 112 = 2^4·7.
--
-- The sum example uses R = 2: a row j = 1 ≤ R with multiplier 7 and a
-- row j = 2 ≤ R with multiplier 3. The bound exponent is c(s−R) = 2·3 = 6,
-- so 2^6 = 64 divides 2^8·7 + 2^6·3 = 1792 + 192 = 1984, with quotient 31.
module Arithmetic.MinorExponentExample where

open import Data.Nat.Base as ℕ using (z≤n; s≤s)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.MinorExponent

-- A single numerator: 2^4 divides 2^8·7, with quotient 112.
single : two ^ (2 ℕ.* (5 ℕ.∸ 3)) ∣ two ^ (2 ℕ.* (5 ℕ.∸ 1)) * (+ 7)
single = minor-exponent-∣ 2 1 3 5 (+ 7) (s≤s z≤n)

single-quotient : proj₁ single ≡ + 112
single-quotient = refl

-- Two rows, j = 1 and j = 2, both ≤ R = 2: 2^4 divides the sum 1984.
rows : Fin 2 → ℕ
rows zero    = 1
rows (suc _) = 2

multipliers : Fin 2 → ℤ
multipliers zero    = + 7
multipliers (suc _) = + 3

rows≤R : ∀ i → rows i ℕ.≤ 2
rows≤R zero        = s≤s z≤n
rows≤R (suc zero)  = s≤s (s≤s z≤n)

pair : two ^ (2 ℕ.* (5 ℕ.∸ 2))
     ∣ sum (λ i → two ^ (2 ℕ.* (5 ℕ.∸ rows i)) * multipliers i)
pair = minor-exponent-sum-∣ 2 2 5 rows multipliers rows≤R

pair-quotient : proj₁ pair ≡ + 31
pair-quotient = refl
