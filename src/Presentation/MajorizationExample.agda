{-# OPTIONS --safe --without-K #-}
-- Executable examples of the finite majorization calculus.
--
-- a = (3, 1, 1, 1) is majorized by b = (4, 2, 1, −1): equal length and total 6, and every prefix sum of a
-- is at most that of b. The examples below compute both sides of the Legendre identities and of the
-- quadratic Karamata inequality.
module Presentation.MajorizationExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.Majorization using (P; T)
open import Arithmetic.Legendre using (excess)
open import Arithmetic.AbelMajorization using (sq)
open import Arithmetic.SortedConcat using (_⊕_)

a b : List ℤ
a = + 3 ∷ + 1 ∷ + 1 ∷ + 1 ∷ []
b = + 4 ∷ + 2 ∷ + 1 ∷ -[1+ 0 ] ∷ []

-- Equal totals.
totals : T a ≡ + 6
totals = refl

totals-b : T b ≡ + 6
totals-b = refl

-- Prefix sums: (3, 4, 5, 6) and (4, 6, 7, 6).
prefixes-a : P 1 a ∷ P 2 a ∷ P 3 a ∷ P 4 a ∷ [] ≡ + 3 ∷ + 4 ∷ + 5 ∷ + 6 ∷ []
prefixes-a = refl

prefixes-b : P 1 b ∷ P 2 b ∷ P 3 b ∷ P 4 b ∷ [] ≡ + 4 ∷ + 6 ∷ + 7 ∷ + 6 ∷ []
prefixes-b = refl

-- Excess at the entries of b, where the Legendre minimum is attained: (6, 4, 3, 0) versus (2, 2, 0, 0).
excess-b : excess (+ 1) b ∷ excess (+ 2) b ∷ excess (+ 4) b ∷ [] ≡ + 4 ∷ + 2 ∷ + 0 ∷ []
excess-b = refl

excess-a : excess (+ 1) a ∷ excess (+ 2) a ∷ excess (+ 4) a ∷ [] ≡ + 2 ∷ + 1 ∷ + 0 ∷ []
excess-a = refl

-- Legendre: P 2 b = excess 2 b + 2·2 = 2 + 4.
legendre-at-2 : P 2 b ≡ + 6
legendre-at-2 = refl

-- Karamata for squares: 12 ≤ 22.
squares : sq a ∷ sq b ∷ [] ≡ + 12 ∷ + 22 ∷ []
squares = refl

-- Sorted concatenation merges and re-sorts: b ⊕ a = (4, 3, 2, 1, 1, 1, 1, −1).
merge : b ⊕ a ≡ + 4 ∷ + 3 ∷ + 2 ∷ + 1 ∷ + 1 ∷ + 1 ∷ + 1 ∷ -[1+ 0 ] ∷ []
merge = refl

merge-total : T (b ⊕ a) ≡ + 12
merge-total = refl
