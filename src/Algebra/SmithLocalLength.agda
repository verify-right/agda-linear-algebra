{-# OPTIONS --safe --without-K #-}
-- The local length of a presented module depends only on the module.
--
-- A matrix A presents coker A. Two presentations of one module may have
-- different numbers of rows (`Algebra.SmithPresentation`): each factors
-- through the other. Over a Euclidean domain with a uniformizer π, the
-- sum e₀ + ⋯ + e_{k−1} of the π-adic exponents of the first k Smith pivots
-- (`Algebra.SmithLocalExponents`) is the same for both, wherever the first k
-- pivots are nonzero. For k = rank this is the π-adic length of the torsion
-- part of coker A; for ℤ at p it is log_p of the order of the p-primary part.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7 and Ch. XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.SmithLocalLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Data.Product.Base using (_,_)
open import Freyd.RelativeImage R using (Through)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor; prefix; product)
open import Algebra.SmithPresentation R E M using (same-prefix)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation)
open import Algebra.SmithLocalExponents R using (vsum; valuation-product; product-nz; exponent-assoc)

private
  variable m n p : ℕ

-- Mutually factoring presentations have equal partial sums of local exponents.
local-length-presentation : (U : Uniformizer) {A : Matrix m n} {B : Matrix p n}
  (r : S.Result A) (t : S.Result B) → Through A B → Through B A → ∀ k
  (nz : ∀ i → i < k → ¬ (factor (S.Result.normal r) i ≈ 0#))
  (nz′ : ∀ i → i < k → ¬ (factor (S.Result.normal t) i ≈ 0#)) →
  vsum U (factor (S.Result.normal r)) k nz P.≡ vsum U (factor (S.Result.normal t)) k nz′
local-length-presentation U r t f g k nz nz′ with same-prefix r t f g k
... | rt , tr = P.trans (P.sym (valuation-product U _ k nz))
  (P.trans (exponent-assoc U (product-nz U _ k nz) (product-nz U _ k nz′) rt tr)
    (valuation-product U _ k nz′))
