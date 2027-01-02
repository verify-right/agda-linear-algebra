{-# OPTIONS --safe --without-K #-}
-- Liouville's inequality for integer matrices.
--
-- Let A and B be integer matrices, q an integer, and T = A + q·B. Suppose A has rank r over ℚ
-- (`Arithmetic.RationalRank.Rank`, the size of its largest nonzero minor). Take any r + j rows i and
-- r + j columns c, and let M be the (r + j) × (r + j) submatrix of T.
--   * (`minor-divisible`)  q^j divides det M. For q = p^k this is p^(kj) (`pow-prime-power`).
--   * (`liouville`)  If det M ≠ 0 then (q^j)² ≤ det M² ≤ ‖M₁‖² ⋯ ‖M_{r+j}‖², the product of the squared
--     norms of the rows of M (Hadamard, `Matrix.IntegerHadamard.hadamard-ℤ`). Squares replace the
--     absolute value and the root, so no real numbers or logarithms occur.
-- Proof: A = J·F with J : m × r and F : r × n integral (`Matrix.RankFactorization`), so
-- M = J_i·F_c + q·B_{ic} and `Algebra.MinorDivisibility.minor-divisible` applies. A nonzero multiple
-- of q^j has square at least (q^j)².
-- Source: the divisibility and size comparison at the head of `New/Model/Geodesic/Main.lean` (step 2) in the
--   formalization discussed in T. Eto, "Reading OpenAI's proof of the extended Riemann hypothesis".
--   With ‖row‖ ≤ √(r+j)·H for entries bounded by H it gives (p^k)^j ≤ (√(r+j)·H)^(r+j), the integer form of
--   R ≤ r / (1 − h/(k log p)).
module Arithmetic.MinorLiouville where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (tabulate)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _*_; _+_; +≤+) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.IntegerRational using (ι; ordered; square-nonneg)
open import Probability.Order using (Ordered)
open import Arithmetic.RationalRank using (Rank; unique)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; _≋_)
open import Matrix.RankFactorization using (rank-factorization)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
import Matrix.Hadamard Z.+-*-commutativeRing ordered square-nonneg as HZ
open import Matrix.IntegerHadamard using (hadamard-ℤ)
open import Algebra.SmithShape Z.+-*-commutativeRing using (_∥_)
open import Algebra.MinorDivisibility Z.+-*-commutativeRing using (pow) renaming (minor-divisible to minor-divisible-ring)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:*_; _:=_)

private
  -- A rank-r integer matrix factors through r columns.
  factor : ∀ {m n r} (A : Matrix m n) → Rank (λ i j → ι (A i j)) r → Σ (Matrix m r) λ J → Σ (Matrix r n) λ F → J · F ≋ A
  factor {m} {n} {r} A rk = go (rank-factorization A)
    where
    go : (s : Σ ℕ λ r′ → Σ (Matrix m r′) λ J → Σ (Matrix r′ n) λ F → (J · F ≋ A) × Rank (λ i j → ι (A i j)) r′) →
      Σ (Matrix m r) λ J → Σ (Matrix r n) λ F → J · F ≋ A
    go (r′ , J , F , e , rk′) = transport (unique rk′ rk) J F e
      where
      transport : ∀ {r′} → r′ ≡ r → (J : Matrix m r′) (F : Matrix r′ n) → J · F ≋ A → Σ (Matrix m r) λ J → Σ (Matrix r n) λ F → J · F ≋ A
      transport refl J F e = J , F , e

  one≤square : ∀ x → x ≢ + 0 → + 1 ≤ᶻ x * x
  one≤square (+ zero) ne = ⊥-elim (ne refl)
  one≤square (+ suc k) ne = +≤+ (NP.m≤m+n 1 _)
  one≤square -[1+ k ] ne = +≤+ (NP.m≤m+n 1 _)

-- (p^k)^j = p^(kj).
pow-prime-power : ∀ p k j → pow (+ (p ^ k)) j ≡ + (p ^ (k ℕ.* j))
pow-prime-power p k zero = P.cong (λ e → + (p ^ e)) (P.sym (NP.*-zeroʳ k))
pow-prime-power p k (suc j) = P.trans (P.cong (+ (p ^ k) *_) (pow-prime-power p k j))
  (P.trans (P.sym (Z.pos-* (p ^ k) (p ^ (k ℕ.* j))))
    (P.cong (λ e → + e) (P.trans (P.sym (NP.^-distribˡ-+-* p k (k ℕ.* j))) (P.cong (p ^_) (P.sym (NP.*-suc k j))))))

module _ {m n} (A B : Matrix m n) (q : ℤ) {r} (rk : Rank (λ i j → ι (A i j)) r) j
  (i : Fin (r ℕ.+ j) → Fin m) (c : Fin (r ℕ.+ j) → Fin n) where

  -- The (r + j) × (r + j) submatrix of A + q·B on rows i and columns c.
  minor : Matrix (r ℕ.+ j) (r ℕ.+ j)
  minor a b = A (i a) (c b) + q * B (i a) (c b)

  -- Every such minor of A + q·B is divisible by q^j.
  minor-divisible : pow q j ∥ det minor
  minor-divisible = use (factor A rk)
    where
    use : (s : Σ (Matrix m r) λ J → Σ (Matrix r n) λ F → J · F ≋ A) → pow q j ∥ det minor
    use (J , F , e) = minor-divisible-ring q r j (λ a l → J (i a) l) (λ l b → F l (c b)) (λ a b → B (i a) (c b)) minor
      (λ a b → P.cong (_+ q * B (i a) (c b)) (P.sym (e (i a) (c b))))

  -- If it is nonzero, (q^j)² ≤ det² ≤ the product of the squared row norms.
  liouville : det minor ≢ + 0 → pow q j * pow q j ≤ᶻ HZ.norms (tabulate minor)
  liouville ne = Z.≤-trans {pow q j * pow q j} {det minor * det minor} (square-bound {pow q j} {det minor} minor-divisible ne) (hadamard-ℤ minor)
    where
    square-bound : ∀ {w d} → w ∥ d → d ≢ + 0 → w * w ≤ᶻ d * d
    square-bound {w} {d} (x , e) ne = P.subst₂ _≤ᶻ_ (Z.*-identityʳ (w * w)) (P.sym (P.trans (P.cong₂ _*_ e e)
      (solve 3 (λ w x y → (w :* x) :* (w :* x) := (w :* w) :* (x :* x)) refl w x x)))
      (Ordered.*-mono-nonneg ordered (square-nonneg w) (one≤square x nonzero))
      where
      nonzero : x ≢ + 0
      nonzero refl = ne (P.trans e (Z.*-zeroʳ w))
