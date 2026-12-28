{-# OPTIONS --safe --without-K #-}
-- A matrix of determinantal rank r over ℚ factors through ℚ^r.
--
-- If `Arithmetic.RationalRank.Rank A r`, then A = C · D with C : m × r and
-- D : r × n (`factor`). Choose a nonzero r × r minor M = A[i, j]. Then
--
--   C = A[:, j],    D = N · A[i, :],    N a right inverse of M.
--
-- The identity A = C · D is a Schur complement computation. For a row x and a
-- column y, the bordered matrix
--
--   F = [[A x y , A x j], [A i y , M]]        ((r+1) × (r+1))
--
-- has determinant 0 because r+1 exceeds the rank. Multiplying F on the right by
-- the unitriangular matrix [[1, 0], [−N·(A i y), I]] clears the first column
-- below the corner, so
--
--   det F = (A x y − A x j · N · A i y) · det M              (`bordered`).
--
-- Since det M ≠ 0, the bracket vanishes. This is the Schur-complement argument
-- for the rank factorization in Gantmacher, The Theory of Matrices, Vol. 1,
-- Chapter I, §3 (the Frobenius rank theorem), written without division except
-- the inverse of det M, which comes from the adjugate.
module Arithmetic.RationalRankFactor where

open import Data.Nat.Base using (ℕ; suc; _<_; _≤_; s≤s)
open import Data.Nat.Properties using (<-irrefl; 1+n≰n)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Arithmetic.RationalRank using (Rank; rank; module Rank)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; sum-zero; ·-assoc; ·-cong; ·-identityˡ; delta-right
        ; *-distribˡ-sum; *-distribʳ-sum)
import Matrix.IdentityBlocks (CommutativeRing.semiring Q.+-*-commutativeRing) as Identity
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (∑-distrib-+)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; det-mul; det-cong)
open import Matrix.Determinant.Block Q.+-*-commutativeRing using (det-block)
open import Matrix.Determinant.Triangular Q.+-*-commutativeRing using (lower; prod-one)
open import Matrix.Adjugate Q.+-*-commutativeRing using (adj; adjugate-diagonal; adjugate-off)

------------------------------------------------------------------------
-- The identity matrix

I-diag : ∀ {n} (i : Fin n) → I i i ≡ 1ℚ
I-diag = Identity.I-same

I-off : ∀ {n} {i k : Fin n} → i ≢ k → I i k ≡ 0ℚ
I-off = Identity.I-off _ _

------------------------------------------------------------------------
-- A right inverse of a matrix with nonzero determinant

right-inverse : ∀ {r} (M : Matrix r r) → det M ≢ 0ℚ → ∃ λ (N : Matrix r r) → M · N ≋ I
right-inverse {r} M nz = (λ a b → adj M a b * e) , inv
  where
  e : ℚ
  e = 1/_ (det M) {{≢-nonZero nz}}

  d*e : det M * e ≡ 1ℚ
  d*e = Q.*-inverseʳ (det M) {{≢-nonZero nz}}

  scaled : ∀ i k → (M · (λ a b → adj M a b * e)) i k ≡ (M · adj M) i k * e
  scaled i k = trans (sum-cong-≋ {r} (λ l → sym (Q.*-assoc (M i l) (adj M l k) e)))
    (sym (*-distribʳ-sum {r} e (λ l → M i l * adj M l k)))

  inv : M · (λ a b → adj M a b * e) ≋ I
  inv i k with i ≟ k
  ... | yes refl = trans (scaled i i) (trans (cong (_* e) (adjugate-diagonal M i))
    (trans d*e (sym (I-diag i))))
  ... | no ne = trans (scaled i k) (trans (cong (_* e) (adjugate-off M i k ne))
    (trans (Q.*-zeroˡ e) (sym (I-off ne))))

------------------------------------------------------------------------
-- Cancelling a sum against its negation

anti : ∀ {n} (f g : Fin n → ℚ) →
  sum (λ b → f b * g b) + sum (λ b → f b * - g b) ≡ 0ℚ
anti {n} f g = trans (sym (∑-distrib-+ (λ b → f b * g b) (λ b → f b * - g b)))
  (trans (sum-cong-≋ {n} pointwise) (sum-zero n))
  where
  pointwise : ∀ b → f b * g b + f b * - g b ≡ 0ℚ
  pointwise b = trans (sym (Q.*-distribˡ-+ (f b) (g b) (- g b)))
    (trans (cong (f b *_) (Q.+-inverseʳ (g b))) (Q.*-zeroʳ (f b)))

------------------------------------------------------------------------
-- The bordered determinant

private
  -- [[1, 0], [−u, I]]
  shear : ∀ {r} → (Fin r → ℚ) → Matrix (suc r) (suc r)
  shear u zero zero = 1ℚ
  shear u zero (suc b) = 0ℚ
  shear u (suc a) zero = - u a
  shear u (suc a) (suc b) = I a b

  det-shear : ∀ {r} (u : Fin r → ℚ) → det (shear u) ≡ 1ℚ
  det-shear u = trans (lower (shear u) below) (prod-one diag)
    where
    below : ∀ i j → toℕ i < toℕ j → shear u i j ≡ 0ℚ
    below zero zero ()
    below zero (suc b) lt = refl
    below (suc a) zero ()
    below (suc a) (suc b) (s≤s lt) = I-off (λ e → <-irrefl (cong toℕ e) lt)
    diag : ∀ i → shear u i i ≡ 1ℚ
    diag zero = refl
    diag (suc a) = I-diag a

-- det F = (F₀₀ + Σ_b F₀ᵦ · (−uᵦ)) · det M  where u = N · (first column of F).
bordered : ∀ {r} (M N : Matrix r r) → M · N ≋ I → (F : Matrix (suc r) (suc r)) →
  (∀ a b → F (suc a) (suc b) ≡ M a b) →
  det F ≡ (F zero zero + sum (λ b → F zero (suc b) * - sum (λ a → N b a * F (suc a) zero))) * det M
bordered {r} M N inv F border = trans (sym (trans (cong (det F *_) (det-shear u) ) (Q.*-identityʳ (det F))))
  (trans (sym (det-mul F T)) (trans (det-block (F · T) below0) (cong₂ _*_ corner (det-cong block))))
  where
  u : Fin r → ℚ
  u b = sum (λ a → N b a * F (suc a) zero)

  T : Matrix (suc r) (suc r)
  T = shear u

  col : Matrix r 1
  col a _ = F (suc a) zero

  Mu : ∀ a → sum (λ b → M a b * u b) ≡ F (suc a) zero
  Mu a = trans (sym (·-assoc M N col a zero)) (trans (·-cong {A = M · N} {A′ = I} {B = col} {B′ = col} inv (λ _ _ → refl) a zero) (·-identityˡ col a zero))

  corner : (F · T) zero zero ≡ F zero zero + sum (λ b → F zero (suc b) * - u b)
  corner = cong (_+ sum (λ b → F zero (suc b) * - u b)) (Q.*-identityʳ (F zero zero))

  below0 : ∀ a → (F · T) (suc a) zero ≡ 0ℚ
  below0 a = trans (cong₂ _+_ (Q.*-identityʳ (F (suc a) zero))
            (sum-cong-≋ {r} (λ b → cong (_* - u b) (border a b))))
    (trans (cong (_+ sum (λ b → M a b * - u b)) (sym (Mu a))) (anti (λ b → M a b) u))

  block : (λ i j → (F · T) (suc i) (suc j)) ≋ M
  block a b = trans (cong₂ _+_ (Q.*-zeroʳ (F (suc a) zero))
    (sum-cong-≋ {r} (λ l → cong (_* I l b) (border a l)))) (trans (Q.+-identityˡ _) (delta-right b (λ l → M a l)))

------------------------------------------------------------------------
-- Rank factorization

cons : ∀ {r} {X : Set} → X → (Fin r → X) → Fin (suc r) → X
cons x f zero = x
cons x f (suc a) = f a

neg-unique : ∀ {x y} → x + y ≡ 0ℚ → x ≡ - y
neg-unique {x} {y} e = trans (sym (Q.+-identityʳ x))
  (trans (cong (x +_) (sym (Q.+-inverseʳ y)))
    (trans (sym (Q.+-assoc x y (- y))) (trans (cong (_+ - y) e) (Q.+-identityˡ _))))

-- Every (r+1)-bordered minor of a matrix of rank r vanishes.
bordered-zero : ∀ {m n r} {A : Matrix m n} → Rank A r → (x : Fin m) (y : Fin n)
  (i : Fin r → Fin m) (j : Fin r → Fin n) → det (λ a b → A (cons x i a) (cons y j b)) ≡ 0ℚ
bordered-zero {A = A} (rank _ maximal) x y i j with det (λ a b → A (cons x i a) (cons y j b)) Q.≟ 0ℚ
... | yes z = z
... | no nz = ⊥-elim (1+n≰n (maximal (cons x i) (cons y j) nz))

factor : ∀ {m n r} {A : Matrix m n} → Rank A r →
  ∃ λ (C : Matrix m r) → ∃ λ (D : Matrix r n) → C · D ≋ A
factor {m} {n} {r} {A} rk with Rank.witness rk
... | i , j , nz with right-inverse (λ a b → A (i a) (j b)) nz
...   | N , inv = C , D , product
  where
  M : Matrix r r
  M a b = A (i a) (j b)

  C : Matrix m r
  C x b = A x (j b)

  D : Matrix r n
  D b y = sum (λ a → N b a * A (i a) y)

  product : C · D ≋ A
  product x y = trans (neg-unique (anti (λ b → A x (j b)) (λ b → D b y))) (sym (neg-unique s≡0))
    where
    s : ℚ
    s = A x y + sum (λ b → A x (j b) * - D b y)

    s*d≡0 : s * det M ≡ 0ℚ
    s*d≡0 = trans (sym (bordered M N inv (λ a b → A (cons x i a) (cons y j b)) (λ a b → refl)))
      (bordered-zero rk x y i j)

    e : ℚ
    e = 1/_ (det M) {{≢-nonZero nz}}

    s≡0 : s ≡ 0ℚ
    s≡0 = trans (sym (Q.*-identityʳ s)) (trans (cong (s *_) (sym (Q.*-inverseʳ (det M) {{≢-nonZero nz}})))
      (trans (sym (Q.*-assoc s (det M) e)) (trans (cong (_* e) s*d≡0) (Q.*-zeroˡ e))))
