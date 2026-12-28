{-# OPTIONS --safe --without-K #-}
-- A torsion basis and a mapping cone over ℤ, at the prime 2.
--
-- X is 0 → ℤ → ℤ² → ℤ → 0 with matrices (8 −4) and (2 4)ᵀ, in degrees 3, 2, 1. Its homology is ℤ/2 in degree 1, ℤ/4 in
-- degree 2 and 0 in degree 3, so χ X = 1 − 2 + 0 = −1. `characteristic` equates χ X with the alternating sum of the
-- v₂(det Δᵢ) for the computed rows Sᵢ. Agda checks finite length and the first term by evaluation; the value −1 is
-- calculated by hand, because evaluating the other Smith forms during type-checking is slow.
--
-- The chain map f = (2 , 1) goes from C = (2 : ℤ → ℤ) to D = (4 : ℤ → ℤ), in degrees 1 and 2. Here χ C = 1, χ D = 2 and
-- χ (cone f) = 1.
module Algebra.ConeTorsionExample where

open import Data.Nat.Base using (ℕ; suc; _≤_; _<_; s≤s)
open import Data.Nat.Primality using (prime?)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Integer.EuclideanInstance using (euclidean; measure)
open import Integer.WeakKernel using (integerWeakKernel)
open import Algebra.UniformizerValuationInteger 0 (toWitness {a? = prime? 2} _) using (ℤ-uniformizer)
open import Algebra.EulerLength ZP.+-*-commutativeRing euclidean measure integerWeakKernel ℤ-uniformizer
open import Algebra.TorsionDeterminantLength ZP.+-*-commutativeRing euclidean measure integerWeakKernel ℤ-uniformizer
  using (module TorsionBasis; TorsionBasis)
open import Algebra.TorsionBasisExistence ZP.+-*-commutativeRing euclidean measure integerWeakKernel ℤ-uniformizer
open import Algebra.ConeEulerLength ZP.+-*-commutativeRing euclidean measure integerWeakKernel ℤ-uniformizer
open Complex

------------------------------------------------------------------------
-- A torsion basis

dim-X : ℕ → ℕ
dim-X 1 = 1
dim-X 2 = 2
dim-X 3 = 1
dim-X _ = 0

column : Fin 2 → Fin 1 → ℤ
column zero _ = + 2
column (suc _) _ = + 4

row : Fin 1 → Fin 2 → ℤ
row _ zero = + 8
row _ (suc _) = -[1+ 3 ]

d-X : ∀ i → Fin (dim-X (suc i)) → Fin (dim-X i) → ℤ
d-X 1 = column
d-X 2 = row
d-X _ _ _ = + 0

X : Complex
X = record { dim = dim-X ; d = d-X
  ; d² = λ { 0 _ () ; 1 zero zero → refl ; 2 () _ ; (suc (suc (suc _))) () _ } }

X-finite : ∀ i → i < 3 → FiniteLength X i
X-finite 0 _ = refl
X-finite 1 _ = refl
X-finite 2 _ = refl
X-finite (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))

X-above : ∀ i → 3 ≤ i → dim X (suc i) ≡ 0
X-above (suc (suc (suc _))) _ = refl
X-above 1 (s≤s ())
X-above 2 (s≤s (s≤s ()))

X-basis : TorsionBasis X
X-basis = bounded X 3 X-above X-finite

χ-X-first : χ X 1 ≡ + 1
χ-X-first = refl

-- χ X 3 ≡ alternating (TorsionBasis.exponent X-basis) 3. The type is inferred: comparing it with a written type makes
-- Agda evaluate both sides.
χ-X-determinants = characteristic X 3 X-above X-finite refl

------------------------------------------------------------------------
-- A cone

-- k : ℤ → ℤ from degree 2 to degree 1.
dim-times : ℕ → ℕ
dim-times 1 = 1
dim-times 2 = 1
dim-times _ = 0

times : ℤ → Complex
times k = record { dim = dim-times ; d = λ _ _ _ → k
  ; d² = λ { 0 _ () ; 1 () _ ; 2 () _ ; (suc (suc (suc _))) () _ } }

f : ChainMap (times (+ 2)) (times (+ 4))
f = record
  { map = λ { 1 _ _ → + 2 ; 2 _ _ → + 1 ; 0 () _ ; (suc (suc (suc _))) () _ }
  ; commutes = λ { 0 _ () ; 1 zero zero → refl ; (suc (suc _)) () _ }
  }

finite-C : ∀ i → i < 2 → FiniteLength (times (+ 2)) i
finite-C 0 _ = refl
finite-C 1 _ = refl
finite-C (suc (suc _)) (s≤s (s≤s ()))

finite-D : ∀ i → i < 2 → FiniteLength (times (+ 4)) i
finite-D 0 _ = refl
finite-D 1 _ = refl
finite-D (suc (suc _)) (s≤s (s≤s ()))

χ-C : χ (times (+ 2)) 2 ≡ + 1
χ-C = refl

χ-D : χ (times (+ 4)) 2 ≡ + 2
χ-D = refl

private
  difference-one : ∀ {x y z : ℤ} → x ≡ y ℤ.- z → y ≡ + 2 → z ≡ + 1 → x ≡ + 1
  difference-one refl refl refl = refl

-- χ (cone f) 3 ≡ χ D 2 − χ C 2, and χ (cone f) 3 ≡ 1. The types are inferred, as above.
cone-formula = cone-χ f 2 refl refl refl refl finite-C finite-D
χ-cone = difference-one cone-formula χ-D χ-C
