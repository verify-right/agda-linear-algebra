{-# OPTIONS --safe --without-K #-}
-- Length form of the snake lemma for two square matrices of full rank.
--
-- In the row convention of `Freyd.Presentation`, a matrix F : n × n is the map
-- x ↦ x·F on row vectors and presents coker F = Rⁿ / row(F). For square F, G
-- the composite x ↦ (x·F)·G is F·G. The snake lemma (S. Lang, Algebra,
-- rev. 3rd ed., Ch. III, §9) gives the exact sequence
--   0 → ker F → ker(F·G) → ker G → coker F → coker(F·G) → coker G → 0.
-- If det F and det G are nonzero, then over Frac R both maps are injective, so
-- the kernels vanish and the sequence is 0 → coker F → coker(F·G) → coker G → 0.
-- Lengths add along it. Here this is proved directly by matrices: with
-- ℓ(coker A) the π-adic sum of the Smith exponents of A (`Algebra.SmithLocalLength`),
--   ℓ(coker (F·G)) + 0 = ℓ(coker F) + ℓ(coker G)          (`length-snake-square`).
-- The proof is v(det(F·G)) = v(det F) + v(det G) (`det-mul`, `valuation-mul`)
-- together with v(det A) = ℓ(coker A) (`Algebra.SmithDeterminantValuation`).
-- The correction term is 0 here; for maps that are not injective over
-- Frac R it is a length built from ker G and im F, not treated in this module.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthSnakeSquare {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Determinant R using (det; det-mul)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; valuation-mul; *-nz)
open import Algebra.SmithLocalExponents R using (vsum; exponent-cong)
open import Algebra.SmithDeterminantValuation R E M using (det-nz; det-valuation; det-pivots-nz)

private variable n : ℕ

-- Nonzero pivots of F and G force nonzero pivots of F·G.
product-pivots-nz : (U : Uniformizer) {F G : Matrix n n}
  (rF : S.Result F) (rG : S.Result G) (rFG : S.Result (F · G)) →
  (∀ i → i < n → ¬ (factor (S.Result.normal rF) i ≈ 0#)) →
  (∀ i → i < n → ¬ (factor (S.Result.normal rG) i ≈ 0#)) →
  ∀ i → i < n → ¬ (factor (S.Result.normal rFG) i ≈ 0#)
product-pivots-nz U {F} {G} rF rG rFG nzF nzG = det-pivots-nz rFG
  (λ z → *-nz U (det-nz U rF nzF) (det-nz U rG nzG) (trans (sym (det-mul F G)) z))

-- ℓ(coker (F·G)) + 0 = ℓ(coker F) + ℓ(coker G).
length-snake-square : (U : Uniformizer) {F G : Matrix n n}
  (rF : S.Result F) (rG : S.Result G) (rFG : S.Result (F · G))
  (nzF : ∀ i → i < n → ¬ (factor (S.Result.normal rF) i ≈ 0#))
  (nzG : ∀ i → i < n → ¬ (factor (S.Result.normal rG) i ≈ 0#)) →
  vsum U (factor (S.Result.normal rFG)) n (product-pivots-nz U rF rG rFG nzF nzG) ℕ.+ 0
    P.≡ vsum U (factor (S.Result.normal rF)) n nzF ℕ.+ vsum U (factor (S.Result.normal rG)) n nzG
length-snake-square U {F = F} {G} rF rG rFG nzF nzG = P.trans (NP.+-identityʳ _)
  (P.trans (P.sym (det-valuation U rFG nzFG))
    (P.trans (exponent-cong U (det-nz U rFG nzFG) (*-nz U fz gz) (det-mul F G))
      (P.trans (valuation-mul U (det F) (det G) fz gz)
        (P.cong₂ ℕ._+_ (det-valuation U rF nzF) (det-valuation U rG nzG)))))
  where
  import Data.Nat.Properties as NP
  nzFG = product-pivots-nz U rF rG rFG nzF nzG
  fz = det-nz U rF nzF
  gz = det-nz U rG nzG
