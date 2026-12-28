{-# OPTIONS --safe --without-K #-}
-- The determinantal rank over ℚ is multiplicative on Kronecker products.
--
--   Rank A rA → Rank B rB → Rank (A ⊗ B) (rA * rB)          (`rank-⊗`).
--
-- (≥) A nonzero rA × rA minor of A and a nonzero rB × rB minor of B give the
--   product minor of A ⊗ B on the index maps i ⊠ k, j ⊠ l, whose determinant is
--   det(A-minor)^rB · det(B-minor)^rA (`Matrix.KroneckerMinor.det-minor-⊗`).
--   A product of nonzero rationals is nonzero.
-- (≤) Factor A = C · D through ℚ^rA and B = C′ · D′ through ℚ^rB
--   (`Arithmetic.RationalRankFactor.factor`). The mixed-product law gives
--   A ⊗ B = (C ⊗ C′) · (D ⊗ D′) (`⊗-factor`), a factorization through
--   ℚ^(rA·rB), so every larger minor vanishes
--   (`Arithmetic.RationalRankBound.minor-bound`).
--
-- Over a finite field the corresponding statement is
-- `LinearAlgebra.KroneckerRank`; no counterpart over ℚ is in the sibling
-- libraries.
module Arithmetic.RationalRankKronecker where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.Fin.Base using (Fin; zero)
open import Data.Product.Base using (∃; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Q.+-*-commutativeRing) using (_^_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Arithmetic.RationalRank using (Rank; rank; module Rank)
open import Arithmetic.RationalRankFactor using (factor)
open import Arithmetic.RationalRankBound using (minor-bound; rank-of-factor)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix; _·_; _≋_)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing)
  using (_⊗_; mixed-product; ⊗-cong; power)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; det-cong)
open import Matrix.KroneckerMinor Q.+-*-commutativeRing using (_⊠_; det-minor-⊗)

*-nonzero : ∀ {x y} → x ≢ 0ℚ → y ≢ 0ℚ → x * y ≢ 0ℚ
*-nonzero {x} {y} nx ny xy0 = ny (trans (sym (Q.*-identityˡ y))
  (trans (cong (_* y) (sym (Q.*-inverseˡ x {{≢-nonZero nx}})))
    (trans (Q.*-assoc (1/_ x {{≢-nonZero nx}}) x y)
      (trans (cong (1/_ x {{≢-nonZero nx}} *_) xy0) (Q.*-zeroʳ (1/_ x {{≢-nonZero nx}}))))))

^-nonzero : ∀ {x} n → x ≢ 0ℚ → x ^ n ≢ 0ℚ
^-nonzero ℕ.zero nx = λ ()
^-nonzero (ℕ.suc n) nx = *-nonzero nx (^-nonzero n nx)

-- A factorization of A through ℚ^a and of B through ℚ^b factors A ⊗ B through ℚ^(a·b).
⊗-factor : ∀ {m n p q a b} {A : Matrix m n} {B : Matrix p q}
  (C : Matrix m a) (D : Matrix a n) (C′ : Matrix p b) (D′ : Matrix b q) →
  C · D ≋ A → C′ · D′ ≋ B → (C ⊗ C′) · (D ⊗ D′) ≋ A ⊗ B
⊗-factor C D C′ D′ e e′ x y = trans (mixed-product C C′ D D′ x y) (⊗-cong e e′ x y)

rank-⊗ : ∀ {m n p q rA rB} {A : Matrix m n} {B : Matrix p q} →
  Rank A rA → Rank B rB → Rank (A ⊗ B) (rA ℕ.* rB)
rank-⊗ {m} {n} {p} {q} {rA} {rB} {A} {B} ra rb = rank (lower (Rank.witness ra) (Rank.witness rb)) upper
  where
  lower : (∃ λ (i : Fin rA → Fin m) → ∃ λ (j : Fin rA → Fin n) → det (λ a b → A (i a) (j b)) ≢ 0ℚ) →
    (∃ λ (k : Fin rB → Fin p) → ∃ λ (l : Fin rB → Fin q) → det (λ a b → B (k a) (l b)) ≢ 0ℚ) →
    ∃ λ (u : Fin (rA ℕ.* rB) → Fin (m ℕ.* p)) → ∃ λ (v : Fin (rA ℕ.* rB) → Fin (n ℕ.* q)) →
      det (λ a b → (A ⊗ B) (u a) (v b)) ≢ 0ℚ
  lower (i , j , na) (k , l , nb) = i ⊠ k , j ⊠ l , λ z →
    *-nonzero (^-nonzero rB na) (^-nonzero rA nb) (trans (sym (det-minor-⊗ A B i j k l)) z)

  upper : ∀ {s} (u : Fin s → Fin (m ℕ.* p)) (v : Fin s → Fin (n ℕ.* q)) →
    det (λ a b → (A ⊗ B) (u a) (v b)) ≢ 0ℚ → s ≤ rA ℕ.* rB
  upper u v nz = upper′ (factor ra) (factor rb)
    where
    upper′ : (∃ λ (C : Matrix m rA) → ∃ λ (D : Matrix rA n) → C · D ≋ A) →
      (∃ λ (C : Matrix p rB) → ∃ λ (D : Matrix rB q) → C · D ≋ B) → _ ≤ rA ℕ.* rB
    upper′ (C , D , e) (C′ , D′ , e′) = minor-bound (C ⊗ C′) (D ⊗ D′) (⊗-factor C D C′ D′ e e′) u v nz

------------------------------------------------------------------------
-- Kronecker powers

-- The 1 × 1 matrix [1] has rank 1 = r ^ 0.
rank-unit : Rank {1} {1} (λ _ _ → 1ℚ) 1
rank-unit = rank-of-factor {A = λ _ _ → 1ℚ} (λ _ _ → 1ℚ) (λ _ _ → 1ℚ) (λ _ _ → refl)
  (λ _ → zero) (λ _ → zero) (λ ())

-- rk(A^⊗k) = rk(A)^k.
rank-power : ∀ {m n r} {A : Matrix m n} k → Rank A r → Rank (power k A) (r ℕ.^ k)
rank-power ℕ.zero ra = rank-unit
rank-power (ℕ.suc k) ra = rank-⊗ ra (rank-power k ra)
