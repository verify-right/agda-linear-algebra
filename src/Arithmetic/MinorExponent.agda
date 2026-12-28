{-# OPTIONS --safe --without-K #-}
-- Divisibility of a power-of-two numerator by a smaller power, and the
-- same fact for a finite sum of such numerators.
--
-- A row of numerators is cleared by dividing out 2^b, then shifted by a
-- further s − j places where j is the row's own index. Write c = q + b
-- for the clearing exponent plus the row shift's own base. If j ≤ R for
-- a common bound R, every one of these numerators, after the shift, is
-- divisible by 2^(c(s−R)): the exponent only grows as j decreases
-- towards R. The same holds for the sum of such terms with an arbitrary
-- integer multiplier on each row. The lemmas below take c directly,
-- since q and b are never used separately; a caller instantiates
-- c := q + b.
--
-- Both facts are immediate instances of the generic ring lemmas in
-- `Matrix.DivisibilityBudget` (divisibility of ascending powers `^-∣`,
-- and divisibility of a finite sum of multiples `∣-sum`), applied to the
-- commutative ring of integers. No new divisibility machinery is needed;
-- this module only supplies the monotonicity of natural subtraction and
-- multiplication that puts the exponents in the right order, together
-- with the one missing ring fact — that dividing a factor of a product
-- divides the whole product (`∣-mulʳ`).
--
-- Only j ≤ R is used. Natural subtraction s − j and s − R are total and
-- `∸-monoʳ-≤` is unconditional, so no bound on j or R by s is needed for
-- this arithmetic fact, even though the intended use (numerators after
-- clearing b bits from every row of a matrix of height s) always has
-- j ≤ R ≤ s.
--
-- Source: `Matrix.DivisibilityBudget` at the pinned revision used
-- elsewhere in this queue:
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/DivisibilityBudget.agda
-- Context (not a port of a numbered theorem, only the supporting
-- arithmetic): "Arithmetic tensor geometry",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.MinorExponent where

open import Data.Integer.Base public using (ℤ; +_; _*_)
open import Data.Integer.Properties
  using (+-*-commutativeRing; *-assoc; *-comm)
open import Data.Nat.Base as ℕ public using (ℕ; _≤_; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base public using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; cong; trans; sym)

open import Matrix.DivisibilityBudget +-*-commutativeRing public
  using (_∣_; ∣-sum; ^-∣; _^_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring +-*-commutativeRing)
  public using (sum)

------------------------------------------------------------------------
-- A ring fact missing from `Matrix.DivisibilityBudget`: a divisor of a
-- factor divides any multiple of that factor.

∣-mulʳ : ∀ {d m} (x : ℤ) → d ∣ m → d ∣ m * x
∣-mulʳ {d} {m} x (q , eq) = q * x , trans (cong (_* x) eq) step
  where
  step : (q * d) * x ≡ (q * x) * d
  step = trans (*-assoc q d x)
           (trans (cong (q *_) (*-comm d x)) (sym (*-assoc q x d)))

------------------------------------------------------------------------
-- The numerator exponent, base 2 as an integer.

two : ℤ
two = + 2

-- A single numerator, after clearing c := q + b bits in total and
-- shifting by s − j, is divisible by the power at the common bound R,
-- for any integer multiplier x. Stated for an arbitrary exponent c
-- rather than a sum q + b: the proof never uses q and b separately, so
-- this is the weakest hypothesis, and the row's own c = q + b is the
-- instance used at the call site. c, j, R, s are explicit: each occurs
-- only combined with another argument in the conclusion (as c*(s∸R) and
-- c*(s∸j)), through the non-injective functions _*_ and _∸_, which
-- Agda's unifier cannot invert, so leaving them implicit would make
-- every use site fail to infer them.
minor-exponent-∣ : ∀ c j R s (x : ℤ) → j ≤ R →
  two ^ (c ℕ.* (s ∸ R)) ∣ two ^ (c ℕ.* (s ∸ j)) * x
minor-exponent-∣ c j R s x j≤R =
  ∣-mulʳ x (^-∣ two (ℕP.*-monoʳ-≤ c (ℕP.∸-monoʳ-≤ s j≤R)))

-- The sum over a finite index set of such numerators, one shift j i ≤ R
-- and one integer multiplier x i per index, is divisible by the same
-- power at R.
minor-exponent-sum-∣ : ∀ c R s {n} (j : Fin n → ℕ) (x : Fin n → ℤ) →
  (∀ i → j i ≤ R) →
  two ^ (c ℕ.* (s ∸ R)) ∣ sum (λ i → two ^ (c ℕ.* (s ∸ j i)) * x i)
minor-exponent-sum-∣ c R s j x j≤R =
  ∣-sum (λ i → two ^ (c ℕ.* (s ∸ j i)) * x i)
        (λ i → minor-exponent-∣ c (j i) R s (x i) (j≤R i))
