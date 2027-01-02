{-# OPTIONS --safe --without-K #-}
-- Power sums of the L-series of the quadratic character, for every r, from the point counts.
--
-- Setting: `Matrix.QuadraticLSeries` (F_q odd, q = suc Q, f = X^(m+1) + … monic of degree m + 1 = 2j + 1, L = Σ Lcoeff n Tⁿ).
-- Hypothesis `count`, for every r ≥ 1 (the closed form of `LinearAlgebra.FiniteFieldQuadraticSum.Count.affine-count≡`
-- on the degree-r extension K of F_q, with `AA r` the number of affine points of y² = f(x) over K):
--     AA r = q^(r+1) + Sdiv (r+1).
-- Conclusion: the truncation of L at degree m, whose coefficients vanish above m, has
--     powerSum (series (suc m) Lcoeff) (suc r) = (q^(suc r) + 1) ⊖ suc (AA r)   for every r,
-- over ℤ (`Matrix.PointCountPowerSumAll`) and, for any cq with cq n = ι (Lcoeff n), over ℚ
-- (`Matrix.PointCountPowerSumRational`), in the form of the hypothesis `power-sum` of `Curves.SharpTraceHyperelliptic`.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (Σ)
open import Data.Nat.Base as ℕ using (ℕ; suc; _^_; _+_; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Data.List.Base using (List; length)
open import Data.Rational.Base as ℚ using (ℚ)
import LinearAlgebra.FiniteFieldUnits as FFU
import Data.Integer.Properties as ℤP
open import Rational.IntegerEmbedding using (ι)
open import Polynomial.PowerSumRecursion ℤP.+-*-commutativeRing using (powerSum)
open import Polynomial.LogDerivative ℤP.+-*-commutativeRing using (series)


open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
import Matrix.OrderedSymmetricForm as OSF

module Matrix.QuadraticPowerSumAll {K : Set}
  {_⊕_ _⊗_ : K → K → K} {⊖_ : K → K} {𝟘 𝟙 : K}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality K)
  (inverse : ∀ x → x ≢ 𝟘 → Σ K λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {Q : ℕ} (to : K → Fin (suc Q)) (from : Fin (suc Q) → K)
  (from-to : ∀ x → from (to x) ≡ x) (to-from : ∀ i → to (from i) ≡ i)
  {U : List K} (units : FFU.UnitList isField _≟_ inverse nontrivial U)
  (h : ℕ) (h>0 : 0 ℕ.< h) (len : length U ≡ h ℕ.+ h) (neg : (⊖ 𝟙) ≢ 𝟙)
  (m : ℕ) (g : ℕ → K) (c : K) (j : ℕ) (m≡j+j : m ≡ j ℕ.+ j)
  where

import Matrix.QuadraticLSeries isField _≟_ inverse nontrivial to from from-to to-from units h h>0 len neg m g c j m≡j+j as QLS

module _ (AA : ℕ → ℕ)
  (count : ∀ r → + AA r ≡ + (suc Q ^ suc r) ℤ.+ QLS.Sdiv (suc r)) where

  private
    L-ps : ∀ r M′ → r < M′ → powerSum (series (suc M′) QLS.Lcoeff) (suc r) ≡ ℤ.- QLS.Sdiv (suc r)
    L-ps r M′ lt = QLS.L-powerSum-divisor M′ r lt

  import Matrix.PointCountPowerSumAll QLS.Lcoeff QLS.Sdiv m Q QLS.Lcoeff-vanishes QLS.Lcoeff-zero AA count L-ps as PCA

  -- Over ℤ, for every r.
  power-sum-all-ℤ : ∀ r → powerSum (series (suc m) QLS.Lcoeff) (suc r) ≡ (suc Q ^ suc r + 1) ⊖ suc (AA r)
  power-sum-all-ℤ = PCA.power-sum-all

  -- Over ℚ, for c n = ι (Lcoeff n).
  module ToℚQ (cq : ℕ → ℚ) (cq≡ : ∀ n → cq n ≡ ι (QLS.Lcoeff n)) where
    import Matrix.PointCountPowerSumRational QLS.Lcoeff cq cq≡ m as PCQ
    private
      R = OSF.DiscreteOrderedField.commutativeRing ℚ-field
    import Polynomial.PowerSumRecursion R as PQ
    import Polynomial.LogDerivative R as LQ

    power-sum-all-ℚ : ∀ r → PQ.powerSum (LQ.series (suc m) cq) (suc r) ≡ ι ((suc Q ^ suc r + 1) ⊖ suc (AA r))
    power-sum-all-ℚ r = PCQ.power-sum-ℚ Q r (suc (AA r)) (power-sum-all-ℤ r)
