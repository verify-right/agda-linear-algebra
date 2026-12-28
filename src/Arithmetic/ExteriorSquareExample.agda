{-# OPTIONS --safe --without-K #-}
-- Examples for `Arithmetic.ExteriorSquare`, over ℤ.
--  * n = 3: −I has ∧²(−I) = I (scalar c = −1, c² = 1).
--  * n = 2: B = [1 1; 0 1] has ∧²B = (det B) = 1 but is not scalar; the hypothesis n ≥ 3 is needed.
--  * ℤ/8: 3·3 = 9 ≡ 1 but 3 ≢ ±1, so c² = 1 does not force c = ±1 in a ring with zero divisors
--    (the arithmetic fact is checked on ℕ; the ring ℤ/8 itself is not built here).
module Arithmetic.ExteriorSquareExample where

open import Data.Nat.Base using (ℕ; _%_; _*_; s≤s)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; I)
open import Arithmetic.ExteriorSquare ZP.+-*-isCommutativeRing

negI : Matrix 3 3
negI i j = ℤ.- (+ 1) ℤ.* I i j

negI-wedge² : Wedge² negI
negI-wedge² = scalar-wedge² negI (ℤ.- (+ 1)) refl (λ i j → refl)

B₂ : Matrix 2 2
B₂ fz fz = + 1
B₂ fz (fs fz) = + 1
B₂ (fs fz) fz = + 0
B₂ (fs fz) (fs fz) = + 1

-- ∧²B₂ = I (a single minor, the determinant 1), yet B₂ is not scalar.
B₂-wedge² : Wedge² B₂
B₂-wedge² fz fz j l ()
B₂-wedge² fz (fs fz) fz (fs fz) _ _ = refl
B₂-wedge² fz (fs fz) fz fz _ ()
B₂-wedge² fz (fs fz) (fs fz) fz _ ()
B₂-wedge² fz (fs fz) (fs fz) (fs fz) _ (s≤s ())
B₂-wedge² (fs fz) fz j l () _
B₂-wedge² (fs fz) (fs fz) j l (s≤s ())

B₂-not-scalar : ¬ (∀ i j → B₂ i j ≡ B₂ fz fz ℤ.* I i j)
B₂-not-scalar s with s fz (fs fz)
... | ()

mod8 : (3 * 3) % 8 ≡ 1
mod8 = refl

three-not-unit-root : ¬ (3 % 8 ≡ 1)
three-not-unit-root ()

------------------------------------------------------------------------
-- Composition (`Arithmetic.ExteriorSquareComposition`): A = [1 2; 3 4], B = [0 1; 1 1] over ℤ.
-- mn (A·B) 0 1 0 1 = det (A·B) = 2 = mn A 0 1 0 1 · mn B 0 1 0 1 = (−2)(−1).
open import Arithmetic.ExteriorSquareComposition ZP.+-*-isCommutativeRing using (wedge²-mul)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (_·_)

MA MB : Matrix 2 2
MA fz fz = + 1
MA fz (fs fz) = + 2
MA (fs fz) fz = + 3
MA (fs fz) (fs fz) = + 4
MB fz fz = + 0
MB fz (fs fz) = + 1
MB (fs fz) fz = + 1
MB (fs fz) (fs fz) = + 1

minor-product : mn (MA · MB) fz (fs fz) fz (fs fz) ≡ + 2
minor-product = refl

-- The identity at these indices, instantiated.
cauchy-binet-instance : mn (MA · MB) fz (fs fz) fz (fs fz) ≡ _
cauchy-binet-instance = wedge²-mul MA MB fz (fs fz) fz (fs fz)
