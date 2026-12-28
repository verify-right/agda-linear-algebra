{-# OPTIONS --safe --without-K #-}
module Arithmetic.MatrixCorrectionExample where

open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (_*_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.SaturationExample using (A)
open import Arithmetic.MatrixCorrection using (module Compute)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  B : Matrix 1 2
  B _ zero = + 0
  B _ (suc zero) = + 5

  module E = Compute A B

source : E.source-index ≡ 6
source = refl

outer : E.outer-index ≡ 5
outer = refl

target : E.target-index ≡ 15
target = refl

ratio : E.ratio ≡ 2
ratio = refl

kernel : E.kernel-index ≡ 2
kernel = trans (sym E.ratio-correct) ratio

corrected : 15 * 2 ≡ 5 * 6
corrected = trans (cong (15 *_) (sym kernel)) E.index-law

-- The saturation of t ↦ (2t,2t) is the line spanned by (1,1).
-- Subtracting the coordinates kills that entire line.
private
  open import Data.Integer.Base using (-[1+_])
  line : Matrix 2 1
  line _ _ = + 2

  difference : Matrix 1 2
  difference _ zero = + 1
  difference _ (suc zero) = -[1+ 0 ]

  module L = Compute line difference

line-source : L.source-index ≡ 2
line-source = refl

line-outer : L.outer-index ≡ 1
line-outer = refl

line-target : L.target-index ≡ 1
line-target = refl

line-kernel : L.kernel-index ≡ 2
line-kernel = sym L.ratio-correct

smith-corrected : 15 * 2 ≡ 5 * 6
smith-corrected = trans (cong (15 *_) (sym kernel)) E.smith-law
