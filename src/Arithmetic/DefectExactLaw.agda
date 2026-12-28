{-# OPTIONS --safe --without-K #-}
-- The exact defect law for one composable pair, without any composition structure.
--
--     target + corr ≡ outer + source        (δ(g∘f) + corr = δ g + δ f)
--
-- `ExactLaw target corr outer source` records the four lengths of one pair.  Its consequences (subadditivity,
-- additivity iff corr = 0) do not need composition.  Instances:
--   * `shtuka`        : `Arithmetic.ShtukaExact.Exact.exact`, for any saturation data;
--   * `diagonal`      : `Arithmetic.SaturationDefect.length-additive` (diagonal maps, corr = 0);
--   * `fromCalculus`  : every pair of a `Arithmetic.DefectCalculus.DefectCalculus`;
--   * `six-term`      : `Algebra.LengthSnakeGeneral.length-snake`, the kernel–cokernel sequence of a composite over a
--                       Euclidean domain, if the first map has torsion cokernel.
module Arithmetic.DefectExactLaw where

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_)
open import Data.Nat.Primality using (Prime)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.DefectCalculus using (DefectCalculus)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Arithmetic.Saturation using (Split)
import Arithmetic.ShtukaExact as Shtuka
import Arithmetic.SaturationDefect as Sat
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Algebra.EuclideanSmith
import Algebra.LengthSnakeGeneral
import Algebra.TorsionLength
import Algebra.UniformizerValuation
import Freyd.Kernel
import Matrix.Base

open import Arithmetic.DefectExactLawCore public

-- Instance: the shtuka identity.
module _ {l m n r t} {A : Matrix m n} (v : Matrix l m)
    (s : Split A r) (u : Split (v · Split.J s) t)
    (q : ℕ) (prime : Prime (suc (suc q))) where
  private module E = Shtuka.Exact v s u q prime
  shtuka : ExactLaw E.target E.corr E.outer E.source
  shtuka = record { exact = E.exact }

-- Instance: diagonal maps, length defect (composition adds exponents).
diagonal : ∀ n a b → ExactLaw (Sat.length-defect n (λ i → a i + b i)) 0 (Sat.length-defect n a) (Sat.length-defect n b)
diagonal n a b = additive (Sat.length-additive n a b)

-- Instance: every pair of a defect calculus.
fromCalculus : ∀ {o h} {Obj : Set o} {_⇒_ : Obj → Obj → Set h} (D : DefectCalculus Obj _⇒_) →
  let open DefectCalculus D in ∀ {X Y Z} (g : Y ⇒ Z) (f : X ⇒ Y) → ExactLaw (δ (g ∘ f)) (corr g f) (δ g) (δ f)
fromCalculus D g f = record { exact = DefectCalculus.exact D g f }

-- Instance: the composite F·G of matrices acting on rows, F : Rᵃ → Rᵇ and G : Rᵇ → Rⁿ. The defect of a matrix is the
-- length of the π-primary torsion of its cokernel, and the correction is that of X = ker G/(ker G ∩ im F).
-- Hypothesis: coker F is torsion, that is, F has rank b. Without it the law fails: for F = (p , 1) : ℤ → ℤ² and G the
-- first projection, F·G = p has length 1, while F and G have length 0.
module SixTerm {c ℓ} (R : CommutativeRing c ℓ)
    (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E)
    (wk : Freyd.Kernel.WeakKernel R) (U : Algebra.UniformizerValuation.Uniformizer R) where
  private
    module RM = Matrix.Base (CommutativeRing.semiring R)
    module S = Algebra.EuclideanSmith R E M
    module T = Algebra.TorsionLength R E M
    module L = Algebra.LengthSnakeGeneral R E M wk

  torsion-defect : ∀ {m n} → RM.Matrix m n → ℕ
  torsion-defect A = T.torsion-length U (S.smith A)

  six-term : ∀ {a b n} (F : RM.Matrix a b) (G : RM.Matrix b n) → T.rank (S.smith F) ≡ b →
    ExactLaw (torsion-defect (F RM.· G)) (torsion-defect (L.connecting F G)) (torsion-defect G) (torsion-defect F)
  six-term F G torsion = record { exact = PE.trans
    (L.length-snake U {F = F} {G} (S.smith F) (S.smith G) (S.smith (F RM.· G)) (S.smith (L.connecting F G)) torsion)
    (N.+-comm (torsion-defect F) (torsion-defect G)) }
