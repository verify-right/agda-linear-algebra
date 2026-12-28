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
-- term ½ R log R.
--
--   `rank-bound-ℓ¹-at`  If Σ |entries| of every selected row of T is ≤ s, then (q^j)² ≤ (s²)^R for R = r + j.
--                       This is the form of the source: no factor R^R, so (R − r) log q ≤ R · log s.
--   `norms-bound`       if every squared entry of the rows is ≤ E, the product of the squared row norms is ≤ (k · E)^d.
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
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum; sum-cong-≋)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:+_; _:*_; _:=_; con)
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

-- If every squared row norm is ≤ B, the product of the d squared row norms is ≤ B^d.
norms-rows : ∀ {k d} (M : Fin d → Row k) B → (∀ i → HZ.dot (M i) (M i) ≤ᶻ + B) → HZ.norms (tabulate M) ≤ᶻ + (B ^ d)
norms-rows {k} {zero} M B h = Z.≤-refl
norms-rows {k} {suc d} M B h = Z.≤-trans step (Z.≤-reflexive (P.sym (Z.pos-* B (B ^ d))))
  where
  dd = HZ.dot (M zero) (M zero)
  NN = HZ.norms (tabulate (λ i → M (suc i)))
  PP = + (B ^ d)
  rest : NN ≤ᶻ PP
  rest = norms-rows (λ i → M (suc i)) B (λ i → h (suc i))
  step : dd * NN ≤ᶻ + B * PP
  step = Z.≤-trans {i = dd * NN} {j = dd * PP} {k = + B * PP}
    (Ordered.*-mono-nonneg ordered {dd} {NN} {PP} (HZ.norm-nonneg (M zero)) rest)
    (Z.≤-trans {i = dd * PP} {j = PP * dd} {k = + B * PP} (Z.≤-reflexive (Z.*-comm dd PP))
      (Z.≤-trans {i = PP * dd} {j = PP * + B} {k = + B * PP}
        (Ordered.*-mono-nonneg ordered {PP} {dd} {+ B} (+≤+ ℕ.z≤n) (h zero))
        (Z.≤-reflexive (Z.*-comm PP (+ B)))))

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

------------------------------------------------------------------------
-- Row sums of absolute values (ℓ¹) in place of entrywise bounds: no factor k.

private
  ∣_∣ᶻ : ℤ → ℤ
  ∣ x ∣ᶻ = + ℤ.∣ x ∣

  sq-abs : ∀ x → x * x ≡ ∣ x ∣ᶻ * ∣ x ∣ᶻ
  sq-abs (+ n) = refl
  sq-abs ℤ.-[1+ n ] = refl

  sum-nonneg : ∀ n (f : Fin n → ℤ) → (∀ l → + 0 ≤ᶻ f l) → + 0 ≤ᶻ sum f
  sum-nonneg zero f h = Z.≤-refl
  sum-nonneg (suc n) f h = Z.+-mono-≤ (h zero) (sum-nonneg n (λ i → f (suc i)) (λ i → h (suc i)))

  -- Σ aₗ² ≤ (Σ aₗ)² for aₗ ≥ 0.
  sq-sum : ∀ n (f : Fin n → ℤ) → (∀ l → + 0 ≤ᶻ f l) → sum (λ l → f l * f l) ≤ᶻ sum f * sum f
  sq-sum zero f h = Z.≤-refl
  sq-sum (suc n) f h = Z.≤-trans {i = a * a + Q} {j = a * a + S * S} {k = (a + S) * (a + S)}
    (Z.+-mono-≤ (Z.≤-refl {a * a}) (sq-sum n f′ h′))
    (Z.≤-trans {i = a * a + S * S} {j = (a * a + S * S) + + 0} {k = (a + S) * (a + S)}
      (Z.≤-reflexive (P.sym (Z.+-identityʳ (a * a + S * S))))
      (Z.≤-trans {i = (a * a + S * S) + + 0} {j = (a * a + S * S) + (+ 2 * (a * S))} {k = (a + S) * (a + S)}
        (Z.+-mono-≤ (Z.≤-refl {a * a + S * S}) cross)
        (Z.≤-reflexive (P.sym (expand a S)))))
    where
    a = f zero
    f′ = λ i → f (suc i)
    h′ = λ i → h (suc i)
    Q = sum (λ l → f′ l * f′ l)
    S = sum f′
    cross : + 0 ≤ᶻ + 2 * (a * S)
    cross = Z.≤-trans (Z.≤-reflexive (P.sym (Z.*-zeroʳ (+ 2))))
      (Ordered.*-mono-nonneg ordered {+ 2} {+ 0} {a * S} (+≤+ ℕ.z≤n)
        (Z.≤-trans (Z.≤-reflexive (P.sym (Z.*-zeroʳ a))) (Ordered.*-mono-nonneg ordered {a} {+ 0} {S} (h zero) (sum-nonneg n f′ h′))))
    expand : ∀ x y → (x + y) * (x + y) ≡ (x * x + y * y) + (+ 2 * (x * y))
    expand = solve 2 (λ x y → (x :+ y) :* (x :+ y) := (x :* x :+ y :* y) :+ (con (+ 2) :* (x :* y))) refl

-- A row whose absolute values sum to at most s has squared norm at most s².
dot-ℓ¹ : ∀ {k} (x : Row k) s → sum (λ l → ∣ x l ∣ᶻ) ≤ᶻ + s → HZ.dot x x ≤ᶻ + (s ℕ.* s)
dot-ℓ¹ {k} x s h = Z.≤-trans (Z.≤-reflexive (sum-cong-≋ (λ l → sq-abs (x l))))
  (Z.≤-trans (sq-sum k (λ l → ∣ x l ∣ᶻ) nn)
    (Z.≤-trans {i = S * S} {j = S * + s} {k = + (s ℕ.* s)}
      (Ordered.*-mono-nonneg ordered {S} {S} {+ s} (sum-nonneg k (λ l → ∣ x l ∣ᶻ) nn) h)
      (Z.≤-trans {i = S * + s} {j = + s * S} {k = + (s ℕ.* s)} (Z.≤-reflexive (Z.*-comm S (+ s)))
        (Z.≤-trans {i = + s * S} {j = + s * + s} {k = + (s ℕ.* s)}
          (Ordered.*-mono-nonneg ordered {+ s} {S} {+ s} (+≤+ ℕ.z≤n) h)
          (Z.≤-reflexive (P.sym (Z.pos-* s s)))))))
  where S = sum (λ l → ∣ x l ∣ᶻ)
        nn : ∀ l → + 0 ≤ᶻ ∣ x l ∣ᶻ
        nn l = +≤+ ℕ.z≤n

-- Liouville's inequality with row sums: the hypothesis bounds Σ |T i (c b)| over every selection of columns c
-- (it holds when the row sum Σ |T i l| ≤ s over all columns and c is injective). The factor R^R is gone.
rank-bound-ℓ¹-at : ∀ {m n} (A B : Matrix m n) q {r} → Rank (λ i j → ι (A i j)) r → ∀ j s →
  Rank (λ i l → ι (A i l + q * B i l)) (r ℕ.+ j) →
  (∀ i (c : Fin (r ℕ.+ j) → Fin n) → sum (λ b → ∣ A i (c b) + q * B i (c b) ∣ᶻ) ≤ᶻ + s) →
  pow q j * pow q j ≤ᶻ + ((s ℕ.* s) ^ (r ℕ.+ j))
rank-bound-ℓ¹-at A B q {r} rk j s (rank (i , c , nz) _) h = Z.≤-trans (liouville A B q rk j i c nonzero)
  (norms-rows (minor A B q rk j i c) (s ℕ.* s) (λ a → dot-ℓ¹ (minor A B q rk j i c a) s (h (i a) c)))
  where
  nonzero : det (minor A B q rk j i c) ≢ + 0
  nonzero e = nz (P.trans (P.sym (det-hom (minor A B q rk j i c))) (P.cong ι e))
