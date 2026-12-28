{-# OPTIONS --safe --without-K #-}
-- Integral rank factorization.
--
-- Every integer matrix A : m × n factors as A = J·F with J : m × r and F : r × n integral, where r is the
-- determinantal rank of A over ℚ (`Arithmetic.RationalRank.Rank`): J·F ≋ A and Rank (ι A) r.
-- Construction: the Smith normal form `Integer.Smith.smith` gives the saturation split `Arithmetic.Saturation.Split`
-- (A = J·F with an integral left inverse of J), and `Arithmetic.RationalRank.smith-rank` gives the rank.
-- No scaling is needed: for a matrix with entries in 2^(−b)ℤ, apply this to 2^b·A (`Matrix.DyadicDeterminantBound`).
-- Reference: Smith normal form, e.g. Newman, Integral Matrices (1972), Ch. II.
module Matrix.RankFactorization where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
import Data.Integer.Properties as Z
open import Data.Product.Base using (Σ; _×_; _,_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; _≋_)
open import Integer.Smith using (smith; Result)
open import Arithmetic.Saturation using (Split; saturate)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; smith-rank)

rank-factorization : ∀ {m n} (A : Matrix m n) →
  Σ ℕ λ r → Σ (Matrix m r) λ J → Σ (Matrix r n) λ F → (J · F ≋ A) × Rank (λ i j → ι (A i j)) r
rank-factorization A = _ , Split.J sp , Split.F sp , Split.factor sp , smith-rank (smith A)
  where
  sp = saturate A
