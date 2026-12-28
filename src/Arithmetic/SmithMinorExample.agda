{-# OPTIONS --safe --without-K #-}
module Arithmetic.SmithMinorExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Divisibility.Signed using (_∣_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (_≤_)
open import Data.Product.Base using (∃)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Integer.Smith using (smith)
open import Arithmetic.SmithMinor using (module Certificate)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

private
  A : Matrix 2 3
  A zero zero = + 2
  A (suc zero) (suc zero) = + 3
  A (suc zero) (suc (suc zero)) = + 5
  A _ _ = + 0

  module C = Certificate (smith A)

  first last : Fin 2 → Fin 3
  first zero = zero
  first (suc zero) = suc zero
  last zero = zero
  last (suc zero) = suc (suc zero)

-- The nonzero ordered maximal minors have absolute values 6 and 10.
pivot-product : C.d ≡ 2
pivot-product = refl

six : + 2 ∣ + 6
six = C.minor (λ i → i) first

ten : + 2 ∣ + 10
ten = C.minor (λ i → i) last

height : 2 ≤ 6
height = C.bound (λ i → i) first (λ ())

witness : ∃ λ (i : Fin 2 → Fin 2) → ∃ λ (j : Fin 2 → Fin 3) → det (λ a b → A (i a) (j b)) ≢ + 0
witness = C.nonzero

open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; smith-rank)
open import Arithmetic.SmithPrimeBudget using (module For)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using ([]; _∷_)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)

rational-rank : Rank (λ i j → ι (A i j)) 2
rational-rank = smith-rank (smith A)

-- The first two columns give determinant 6. Both 2 and 3 contribute.
private
  B : Matrix 2 2
  B i j = A i (first j)

two-primes : 6 ≤ 6
two-primes = For.minor-bound (smith B) {qs = 0 ∷ 1 ∷ []}
  (from-yes (prime? 2) ∷ from-yes (prime? 3) ∷ [])
  (((λ ()) ∷ []) ∷ [] ∷ []) (λ i → i) (λ i → i) (λ ())

open import Arithmetic.SmithHadamard using (module Comparison)
import Data.Integer.Base

-- Orthogonal rows make Hadamard's inequality exact.
private module H = Comparison.Selected (smith B) (λ i → i) (λ i → i)

sharp : + 36 Data.Integer.Base.≤ + 36
sharp = H.index-bound (λ ())
