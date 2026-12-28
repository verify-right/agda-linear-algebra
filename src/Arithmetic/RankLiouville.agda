{-# OPTIONS --safe --without-K #-}
-- Rank bound from Liouville's inequality, integer form.
--
-- Let A and B be integer matrices and q an integer. Suppose A has rank r over ℚ and T = A + q·B has rank R ≥ r.
-- Suppose the squared entries of T are at most E. Then the minor of size R that shows rank T = R is nonzero,
-- q^(R−r) divides it, and Hadamard's inequality bounds it:
--
--   (q^(R−r))² ≤ (R · E)^R.                                           (`rank-bound`)
--
-- For q = p^k and entries of absolute value at most H = e^h this is the inequality
-- (R − r) k log p ≤ R (h + ½ log R) before taking logarithms; it gives R ≤ r / (1 − h / (k log p)) up to the
-- term ½ R log R. No real numbers occur in the statement. The row-sum version in the source replaces
-- R·E by the squared sum of absolute values of a row; it is stronger when rows are sparse.
--   `norms-bound`   if every squared entry of the rows is ≤ E, the product of the squared row norms is ≤ (k · E)^d.
--
-- Source: head comment of `New/Model/Geodesic/Main.lean` (Liouville's inequality for a geodesic functional):
-- "let T = A + p^k B over ℤ have rank R, rank A = r, ... A nonzero R × R minor of T is at most exp (h R) and
-- divisible by p^(k (R − r)), so R ≤ r / (1 − h / (k log p)) if h < k log p."
module Arithmetic.RankLiouville where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; lookup)
open import Data.Product.Base using (Σ; ∃; _,_; _×_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _*_; _+_; +≤+) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Arithmetic.IntegerRational using (ι; ordered; square-nonneg; injective)
open import Arithmetic.RationalRank using (Rank; rank)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; Row)
import Matrix.Hadamard Z.+-*-commutativeRing ordered square-nonneg as HZ
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum)
import Data.Rational.Properties as QP
open import Data.Rational.Base using (0ℚ)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing QP.+-*-commutativeRing ι Arithmetic.IntegerRational.isRingHomomorphism using (det-hom)
open import Arithmetic.MinorLiouville using (minor; liouville; pow-prime-power)
open import Algebra.MinorDivisibility Z.+-*-commutativeRing using (pow)
open import Probability.Order using (Ordered)
open Ordered ordered using (≤-trans) renaming (_≤_ to _≤ₒ_)

private
  ≤-ℤ : ∀ {x y} → x ≤ᶻ y → x ≤ₒ y
  ≤-ℤ h = h

  sum-bound : ∀ n (f : Fin n → ℤ) E → (∀ i → f i ≤ᶻ + E) → sum f ≤ᶻ + (n ℕ.* E)
  sum-bound zero f E h = Z.≤-refl
  sum-bound (suc n) f E h = Z.≤-trans (Z.+-mono-≤ (h zero) (sum-bound n (λ i → f (suc i)) E (λ i → h (suc i))))
    (Z.≤-reflexive (P.sym (Z.pos-+-commute E (n ℕ.* E))))

-- If every squared entry is ≤ E, the product of the squared row norms of a d × k matrix is ≤ (k E)^d.
norms-bound : ∀ {k d} (M : Fin d → Row k) E → (∀ i l → M i l * M i l ≤ᶻ + E) →
  HZ.norms (tabulate M) ≤ᶻ + ((k ℕ.* E) ^ d)
norms-bound {k} {zero} M E h = Z.≤-refl
norms-bound {k} {suc d} M E h = Z.≤-trans step (Z.≤-reflexive (P.sym (Z.pos-* (k ℕ.* E) ((k ℕ.* E) ^ d)) ))
  where
  row : HZ.dot (M zero) (M zero) ≤ᶻ + (k ℕ.* E)
  row = sum-bound k (λ l → M zero l * M zero l) E (h zero)
  rest : HZ.norms (tabulate (λ i → M (suc i))) ≤ᶻ + ((k ℕ.* E) ^ d)
  rest = norms-bound (λ i → M (suc i)) E (λ i → h (suc i))
  step : HZ.dot (M zero) (M zero) * HZ.norms (tabulate (λ i → M (suc i))) ≤ᶻ + (k ℕ.* E) * + ((k ℕ.* E) ^ d)
  step = Z.≤-trans {i = dd * NN} {j = dd * PP} {k = KK * PP}
    (Ordered.*-mono-nonneg ordered {dd} {NN} {PP} (HZ.norm-nonneg (M zero)) rest)
    (Z.≤-trans {i = dd * PP} {j = PP * dd} {k = KK * PP} (Z.≤-reflexive (Z.*-comm dd PP))
      (Z.≤-trans {i = PP * dd} {j = PP * KK} {k = KK * PP}
        (Ordered.*-mono-nonneg ordered {PP} {dd} {KK} (pow-nonneg d) row)
        (Z.≤-reflexive (Z.*-comm PP KK))))
    where dd = HZ.dot (M zero) (M zero)
          NN = HZ.norms (tabulate (λ i → M (suc i)))
          PP = + ((k ℕ.* E) ^ d)
          KK = + (k ℕ.* E)
          pow-nonneg : ∀ d → + 0 ≤ᶻ + ((k ℕ.* E) ^ d)
          pow-nonneg d = +≤+ ℕ.z≤n

-- The rank bound, with the rank written as r + j.
rank-bound-at : ∀ {m n} (A B : Matrix m n) q {r} → Rank (λ i j → ι (A i j)) r → ∀ j E →
  Rank (λ i l → ι (A i l + q * B i l)) (r ℕ.+ j) → (∀ i l → (A i l + q * B i l) * (A i l + q * B i l) ≤ᶻ + E) →
  pow q j * pow q j ≤ᶻ + (((r ℕ.+ j) ℕ.* E) ^ (r ℕ.+ j))
rank-bound-at A B q {r} rk j E (rank (i , c , nz) _) h = Z.≤-trans (liouville A B q rk j i c nonzero)
  (norms-bound (minor A B q rk j i c) E (λ a b → h (i a) (c b)))
  where
  nonzero : det (minor A B q rk j i c) ≢ + 0
  nonzero e = nz (P.trans (P.sym (det-hom (minor A B q rk j i c))) (P.cong ι e))

-- Liouville's inequality for the rank of T = A + q·B.
rank-bound : ∀ {m n} (A B : Matrix m n) q {r R} → Rank (λ i j → ι (A i j)) r →
  Rank (λ i l → ι (A i l + q * B i l)) R → r ≤ R → ∀ E →
  (∀ i l → (A i l + q * B i l) * (A i l + q * B i l) ≤ᶻ + E) →
  pow q (R ℕ.∸ r) * pow q (R ℕ.∸ r) ≤ᶻ + ((R ℕ.* E) ^ R)
rank-bound A B q {r} {R} rk rkT r≤R E h = go (NP.m+[n∸m]≡n r≤R) rkT
  where
  go : ∀ {R′} → r ℕ.+ (R ℕ.∸ r) ≡ R′ → Rank (λ i l → ι (A i l + q * B i l)) R′ →
    pow q (R ℕ.∸ r) * pow q (R ℕ.∸ r) ≤ᶻ + ((R′ ℕ.* E) ^ R′)
  go refl rkT′ = rank-bound-at A B q rk (R ℕ.∸ r) E rkT′ h
