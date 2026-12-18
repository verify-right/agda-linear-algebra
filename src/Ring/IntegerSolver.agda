{-# OPTIONS --safe --without-K #-}
-- Ring solver with integer constants. The implementation is
-- `Polynomial.IntegerSolver` (agda-polynomial-algebra); this module keeps
-- the name used throughout this library.
open import Algebra.Bundles using (CommutativeRing)
module Ring.IntegerSolver {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.IntegerSolver R public
