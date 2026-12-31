{-# OPTIONS --safe --without-K #-}
-- Every rational symmetric matrix is congruent to a diagonal matrix.
--   signed      : G = L·diag(d)·Lᵀ with d of any sign and L invertible
--   diagonalises : M·G·Mᵀ = diag(d) for the inverse M of L
--   congruence  : such a decomposition of E·G·Eᵀ gives one of G when E is invertible
-- Symmetric elimination on the leading entry a of G, with first row v:
--   a ≠ 0: recurse on the Schur complement C − v·vᵀ/a;
--   a = 0, v = 0: recurse on C;
--   a = 0, b = vₖ ≠ 0: add t times row and column k to row and column 0, where
--     t = ±1 makes the new leading entry 2tb + t²Gₖₖ nonzero, then pivot.
-- The counts of positive, negative and zero weights are in `Matrix.SignedLDLInertia`.
-- This is the ℚ instance of `Matrix.OrderedSignedLDL`.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, §4.5 (congruence and Sylvester's law of inertia).
module Matrix.SignedLDL where

open import Matrix.OrderedSymmetricFormRational using (ℚ-field)

open import Matrix.OrderedSignedLDL ℚ-field public
  using (module Signed; Signed; I-sym; diagonalises; congruence; shear; shear-corner; signed)
open import Matrix.OrderedSymmetricFormDiagonal ℚ-field public using (pull; bil-pull)
