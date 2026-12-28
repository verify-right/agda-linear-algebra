{-# OPTIONS --safe --without-K #-}
-- The block-upper-triangular matrix ut P C S = [P C; 0 S] and det [P C; 0 S] = det P · det S (`det-ut`),
-- both from `Matrix.Determinant.BlockTriangular` in agda-linear-algebra.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.BlockTriangularDeterminant {c ℓ} (R : CommutativeRing c ℓ) where

open import Matrix.Determinant.BlockTriangular R public using (ut; det-ut)
