{-# OPTIONS --safe --without-K #-}
-- The determinant of a 2 × 2 matrix: det M = M₀₀ M₁₁ − M₀₁ M₁₀.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.Two {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_)
open import Matrix.Base semiring using (Matrix)
open import Matrix.Determinant R using (det)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)

det-2 : (M : Matrix 2 2) → det M ≈ M zero zero * M (suc zero) (suc zero) + - (M zero (suc zero) * M (suc zero) zero)
det-2 M = solve 4 (λ m n o p → ((((con (+ 0) :* con (+ 1)) :* (con (+ 1) :* con (+ 1))) :* (m :* (o :* con (+ 1))) :+ (((con (+ 1) :* con (+ 1)) :* (con (+ 1) :* con (+ 1))) :* (m :* (p :* con (+ 1))) :+ con (+ 0))) :+ ((((:- con (+ 1) :* con (+ 1)) :* (con (+ 1) :* con (+ 1))) :* (n :* (o :* con (+ 1))) :+ (((con (+ 0) :* con (+ 1)) :* (con (+ 1) :* con (+ 1))) :* (n :* (p :* con (+ 1))) :+ con (+ 0))) :+ con (+ 0))) := m :* p :+ :- (n :* o)) refl
  (M zero zero) (M zero (suc zero)) (M (suc zero) zero) (M (suc zero) (suc zero))
