{-# OPTIONS --safe --without-K #-}
-- Sylvester's law of inertia for rational symmetric matrices.
--   n₊ d, n₋ d, n₀ d : the numbers of positive, negative and zero weights
--   counts           : n₊ d + n₋ d + n₀ d = n
--   positive-bound   : for G = L·diag(d)·Lᵀ with L invertible and any
--   negative-bound     G = L′·diag(d′)·L′ᵀ (L′ of any shape), n₊ d ≤ n₊ d′, n₋ d ≤ n₋ d′
--   sylvester        : two decompositions with L invertible have equal counts
--   inertia          : the counts of `Matrix.SignedLDL.signed`
-- Proof of the bound: if n₊ d′ < n₊ d, the fewer than n linear conditions
--   (xᵀL)ⱼ = 0 for dⱼ ≤ 0,   (xᵀL′)ⱼ = 0 for d′ⱼ > 0
-- have a solution x ≠ 0, and then xᵀGx is both positive and nonpositive.
-- This is the ℚ instance of `Matrix.OrderedInertia`; bounds on the dimensions
-- of subspaces are in `Matrix.OrderedInertiaSubspace`.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, Theorem 4.5.8.
module Matrix.SignedLDLInertia where

open import Matrix.OrderedSymmetricFormRational using (ℚ-field)

open import Matrix.OrderedInertia ℚ-field public
  using (n₊; n₋; n₀; counts; positive-bound; negative-bound; Inertia; count; sylvester; inertia; inertia-unique;
         pull-symmetric; inertia-congruent)
