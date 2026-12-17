{-# OPTIONS --safe --without-K #-}
-- Evaluate these values in compiled code to avoid normalizing Smith
-- transformation matrices during type checking.
module Integer.RelativeExamples where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.ImageMembership using (compute-period; module Period)
open import Integer.BatchMembership using (bounded?)
open import Integer.Division using (image?)
open import Relation.Nullary using (does)
open import Data.Bool.Base using (Bool)

A : Matrix 2 2
A zero zero = + 2
A zero (suc zero) = + 1
A (suc zero) zero = + 0
A (suc zero) (suc zero) = + 2

vertical line primitiveVector : Matrix 2 1
vertical zero _ = + 0
vertical (suc zero) _ = + 1
line zero _ = + 2
line (suc zero) _ = + 4
primitiveVector zero _ = + 1
primitiveVector (suc zero) _ = + 2

-- Expected orders are 4, 0 (infinite order) and 2.
shearOrder outsideOrder lineOrder : ℕ
shearOrder = Period.order (compute-period A vertical)
outsideOrder = Period.order (compute-period line vertical)
lineOrder = Period.order (compute-period line primitiveVector)

-- The primitive generator belongs to the saturation but misses the image.
inside inImage : Bool
inside = does (bounded? line primitiveVector)
inImage = does (image? line primitiveVector)
