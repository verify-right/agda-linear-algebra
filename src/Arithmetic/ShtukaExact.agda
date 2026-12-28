{-# OPTIONS --safe --without-K #-}
-- The exact shtuka identity with kernel correction.
--
-- In the setting of `Arithmetic.ShtukaBudget` (integral matrices, saturation splits, p-local lengths) the three
-- defects satisfy
--     δ_p(vu, S) + corr = δ_p(v, uS) + δ_p(u, S),
-- where corr is the p-local length of the kernel-correction index (`MatrixCorrection.Coordinates.representatives`).
-- `exact` is `MatrixCorrection.Coordinates.Local.length-law`; `ShtukaBudget.Budget.budget` is the inequality obtained by
-- dropping corr ≥ 0.  `zero-correction⇒additive`: the defect is additive exactly when corr = 0.
-- Standard lattice ℤⁿ and lengths of finite indices; the same hypotheses as `ShtukaBudget`.
module Arithmetic.ShtukaExact where

open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Nat.Primality using (Prime)
import Data.Nat.Properties as N
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; subst; trans; cong)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Arithmetic.Saturation using (Split)
open import Arithmetic.DefectExactLawCore using (ExactLaw)
open import Arithmetic.MatrixIndex using (matrix-index)
import Arithmetic.MatrixCorrection as Correction
import Arithmetic.IndexCorrection

module Exact {l m n r t} {A : Matrix m n} (v : Matrix l m)
    (s : Split A r) (u : Split (v · Split.J s) t)
    (q : ℕ) (prime : Prime (suc (suc q))) where
  open Arithmetic.IndexCorrection q prime using (local-length)
  private
    module C = Correction.Coordinates v s u
    module L = C.Local q prime

  source outer target corr : ℕ
  source = local-length (matrix-index (Split.F s) (Split.full s))
  outer = local-length (matrix-index (Split.F u) (Split.full u))
  target = local-length (matrix-index (Split.F C.composite) (Split.full C.composite))
  corr = local-length C.representatives

  exact : target + corr ≡ outer + source
  exact = L.length-law

  law : ExactLaw target corr outer source
  law = record { exact = exact }

  zero-correction⇒additive : corr ≡ 0 → target ≡ outer + source
  zero-correction⇒additive = ExactLaw.zero⇒additive law
