{-# OPTIONS --safe --without-K #-}
-- Extending a basis of U ∩ V to bases of U and of V.
--
-- Let U, V ⊂ ℤⁿ have bases given by the columns of BU : ℤ^n × (q+k) and BV : ℤ^n × (q+l), and let
-- the columns of W : ℤ^n × q lie in both: W = BU·CU = BV·CV.  Suppose W has an integral left
-- inverse M (the columns of W span a saturated sublattice; this holds for a ℤ-basis of U ∩ V when
-- U and V are saturated).  Then M·BU is a left inverse of the coordinate matrix CU, so
-- `Arithmetic.UnimodularCompletion.completion` gives T with [CU | E] invertible, and
-- [W | BU·E] = BU·[CU | E].  Thus (w, u) is again a basis of U, where u = BU·E; likewise for V.
-- The statement does not need BU or BV to be saturated, only that they are bases (invertible change
-- of basis preserves being a basis).
-- Source of the application: the exchange step for sums and intersections of saturated lattices,
-- needed for supermodularity of the covolume (Chen–Yuan, arXiv:2611.28474v2).
module Arithmetic.IntersectionBasisExtension where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _,_; _×_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing) using (hcat; ·-hcat; hcat-cong)
open import Arithmetic.UnimodularCompletion using (completion)

-- The extended family (w, u) = B·T for an invertible T (so det T = ±1 by `Arithmetic.SmithDeterminant.det-unit`).
extend-basis : ∀ {n q k} (B : Matrix n (q ℕ.+ k)) (CU : Matrix (q ℕ.+ k) q) (W : Matrix n q)
  (M : Matrix q n) → M · W ≋ I → B · CU ≋ W →
  ∃ λ (u : Matrix n k) → ∃ λ (T : Matrix (q ℕ.+ k) (q ℕ.+ k)) → Invertible T × (hcat W u ≋ B · T)
extend-basis B CU W M MW BC with completion CU (M · B)
  (≋-trans (·-assoc M B CU) (≋-trans (·-cong {A = M} ≋-refl BC) MW))
... | E , inv = B · E , hcat CU E , inv ,
  ≋-trans (hcat-cong (≋-sym BC) ≋-refl) (≋-sym (·-hcat B CU E))

-- Both lattices at once.
extend-both : ∀ {n q k l} (BU : Matrix n (q ℕ.+ k)) (BV : Matrix n (q ℕ.+ l))
  (CU : Matrix (q ℕ.+ k) q) (CV : Matrix (q ℕ.+ l) q) (W : Matrix n q) (M : Matrix q n) →
  M · W ≋ I → BU · CU ≋ W → BV · CV ≋ W →
  (∃ λ (u : Matrix n k) → ∃ λ T → Invertible T × (hcat W u ≋ BU · T)) ×
  (∃ λ (v : Matrix n l) → ∃ λ T → Invertible T × (hcat W v ≋ BV · T))
extend-both BU BV CU CV W M MW bu bv = extend-basis BU CU W M MW bu , extend-basis BV CV W M MW bv
