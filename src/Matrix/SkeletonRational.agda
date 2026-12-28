{-# OPTIONS --safe --without-K #-}
-- Skeleton factorization over ℚ from the minor form of "rank exactly r".
--
-- Let A : (1+m) × (1+n) over ℚ have some r × r minor nonzero and every (1+r) × (1+r) minor zero.
-- Take p, q maximizing |det A[p,q]| (`Matrix.MaximalMinor.maximal-minor`); this minor is nonzero,
-- so S = A[p,q] has det S · u = 1 for u = 1/det S. With S⁻¹ = u·adj S:
--   * `rank-skeleton`:    A = (A[:,q]·S⁻¹)·A[p,:]  and  (L·A)·(R·S⁻¹) = I_r  (L, R row/column selections).
--   * `bounded-skeleton`: if |A i j| ≤ H, then also |(A[:,q]·S⁻¹) i b| ≤ 1 and |A (p b) j| ≤ H.
-- The bound on X = A[:,q]·S⁻¹ is the Cramer-coefficient bound of `Matrix.MinorInterpolation`: the
-- numerator is a minor A[p[b ↦ i], q], dominated by the maximal minor. Reference: Goreinov,
-- Tyrtyshnikov, Zamarashkin, Linear Algebra Appl. 261 (1997), Thm 2.1.
module Matrix.SkeletonRational where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Vec.Base using (Vec; _∷_; lookup; _[_]≔_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; ∣_∣; _≤_; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix; _·_; _≋_; I; sum; sum-cong-≋)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; D)
open import Matrix.RowCramer Q.+-*-commutativeRing using (coefficient)
open import Matrix.Adjugate Q.+-*-commutativeRing using (adj)
open import Matrix.SkeletonReconstruction Q.+-*-commutativeRing
  using (skeleton; certificate; coefficient-adj; sel-rows; sel-cols)
open import Matrix.MaximalMinor using (minor; rowsOf; maximal-minor)
open import Matrix.MinorInterpolation using (replace-row; bound)
open import Matrix.BoundedFactorization using (max-nonzero)

-- det S ≢ 0 gives the unit hypothesis det S · u = 1 with u = 1/det S.
det-unit : ∀ {r} (S : Matrix r r) (nz : det S ≢ 0ℚ) → det S * 1/_ (det S) {{≢-nonZero nz}} ≡ 1ℚ
det-unit S nz = Q.*-inverseʳ (det S) {{≢-nonZero nz}}

-- Columns A[:,q].
colsOf : ∀ {m n r} → Matrix m n → Vec (Fin n) r → Matrix m r
colsOf A q i j = A i (lookup q j)

-- Rows A[p,:].
rowsSel : ∀ {m n r} → Matrix m n → Vec (Fin m) r → Matrix r n
rowsSel A p b j = A (lookup p b) j

-- S⁻¹ = u·adj S.
inv : ∀ {m n r} → Matrix m n → Vec (Fin m) r → Vec (Fin n) r → ℚ → Matrix r r
inv A p q u a b = u * adj (minor A p q) a b

-- |coefficient| ≤ 1 when the minor A[p,q] is maximal among row selections on columns q.
coefficient-bound : ∀ {m n r} (A : Matrix m n) (p : Vec (Fin m) r) (q : Vec (Fin n) r) →
  (∀ p′ → ∣ det (minor A p′ q) ∣ ≤ ∣ det (minor A p q) ∣) → (nz : det (minor A p q) ≢ 0ℚ) →
  ∀ i b → ∣ coefficient (minor A p q) (1/_ (det (minor A p q)) {{≢-nonZero nz}}) (λ a → A i (lookup q a)) b ∣ ≤ 1ℚ
coefficient-bound A p q max nz i b = bound d u _ (Q.*-inverseʳ d {{≢-nonZero nz}})
  (subst (λ t → ∣ t ∣ ≤ ∣ d ∣) (sym (cong D (replace-row (colsOf A q) p b i))) (max (p [ b ]≔ i)))
  where
  d = det (minor A p q)
  u = 1/_ d {{≢-nonZero nz}}

-- Reconstruction and certificate for a given nonzero minor with vanishing bordered minors.
skeleton-product : ∀ {m n r} (A : Matrix m n) (p : Vec (Fin m) r) (q : Vec (Fin n) r) (nz : det (minor A p q) ≢ 0ℚ) →
  (∀ i j → det (minor A (i ∷ p) (j ∷ q)) ≡ 0ℚ) →
  let B = inv A p q (1/_ (det (minor A p q)) {{≢-nonZero nz}}) in
  A ≋ ((colsOf A q · B) · rowsSel A p)
  × ((sel-rows p · A) · (sel-cols q · B) ≋ I)
skeleton-product A p q nz bz = (λ i j → trans (skeleton A p q du bz i j)
    (sum-cong-≋ (λ b → cong (_* A (lookup p b) j) (coefficient-adj S u (λ a → A i (lookup q a)) b))))
  , proj₁ (certificate A p q du)
  where
  S = minor A p q
  u = 1/_ (det S) {{≢-nonZero nz}}
  du = det-unit S nz

-- Maximal minor of a matrix of minor-rank r: p, q, nonzero evidence and the maximality bound.
maximal-skeleton : ∀ {m n} r (A : Matrix (suc m) (suc n)) →
  (∃ λ (p : Vec (Fin (suc m)) r) → ∃ λ (q : Vec (Fin (suc n)) r) → det (minor A p q) ≢ 0ℚ) →
  ∃ λ (p : Vec (Fin (suc m)) r) → ∃ λ (q : Vec (Fin (suc n)) r) →
    (∀ (p′ : Vec (Fin (suc m)) r) (q′ : Vec (Fin (suc n)) r) → ∣ det (minor A p′ q′) ∣ ≤ ∣ det (minor A p q) ∣) × det (minor A p q) ≢ 0ℚ
maximal-skeleton {m} {n} r A (p₀ , q₀ , nz₀) with maximal-minor {m} {n} r A
... | (p , q) , max = p , q , max , max-nonzero (max p₀ q₀) nz₀

-- Minor form of "rank exactly r": a nonzero r × r minor, all (1+r) × (1+r) minors zero.
rank-skeleton : ∀ {m n} r (A : Matrix (suc m) (suc n)) →
  (∃ λ (p : Vec (Fin (suc m)) r) → ∃ λ (q : Vec (Fin (suc n)) r) → det (minor A p q) ≢ 0ℚ) → (∀ (p : Vec (Fin (suc m)) (suc r)) (q : Vec (Fin (suc n)) (suc r)) → det (minor A p q) ≡ 0ℚ) →
  ∃ λ (p : Vec (Fin (suc m)) r) → ∃ λ (q : Vec (Fin (suc n)) r) → ∃ λ (S⁻¹ : Matrix r r) →
    A ≋ ((colsOf A q · S⁻¹) · rowsSel A p) × ((sel-rows p · A) · (sel-cols q · S⁻¹) ≋ I)
    × (∀ (p′ : Vec (Fin (suc m)) r) (q′ : Vec (Fin (suc n)) r) → ∣ det (minor A p′ q′) ∣ ≤ ∣ det (minor A p q) ∣)
rank-skeleton r A ex vanish with maximal-skeleton r A ex
... | p , q , max , nz = p , q , inv A p q (1/_ (det (minor A p q)) {{≢-nonZero nz}}) , proj₁ sp , proj₂ sp , max
  where sp = skeleton-product A p q nz (λ i j → vanish (i ∷ p) (j ∷ q))

-- Bounded skeleton: |A| ≤ H gives A = X·Y, X = A[:,q]·S⁻¹, Y = A[p,:], |X| ≤ 1, |Y| ≤ H.
bounded-skeleton : ∀ {m n} r (A : Matrix (suc m) (suc n)) (H : ℚ) → (∀ i j → ∣ A i j ∣ ≤ H) →
  (∃ λ (p : Vec (Fin (suc m)) r) → ∃ λ (q : Vec (Fin (suc n)) r) → det (minor A p q) ≢ 0ℚ) → (∀ (p : Vec (Fin (suc m)) (suc r)) (q : Vec (Fin (suc n)) (suc r)) → det (minor A p q) ≡ 0ℚ) →
  ∃ λ (p : Vec (Fin (suc m)) r) → ∃ λ (q : Vec (Fin (suc n)) r) → ∃ λ (S⁻¹ : Matrix r r) →
    A ≋ ((colsOf A q · S⁻¹) · rowsSel A p)
    × (∀ i b → ∣ (colsOf A q · S⁻¹) i b ∣ ≤ 1ℚ) × (∀ b j → ∣ rowsSel A p b j ∣ ≤ H)
    × ((sel-rows p · A) · (sel-cols q · S⁻¹) ≋ I)
bounded-skeleton r A H bd ex vanish with maximal-skeleton r A ex
... | p , q , max , nz = p , q , inv A p q (1/_ (det (minor A p q)) {{≢-nonZero nz}}) , proj₁ sp , (λ i b → subst (λ t → ∣ t ∣ ≤ 1ℚ)
      (coefficient-adj (minor A p q) (1/_ (det (minor A p q)) {{≢-nonZero nz}}) (λ a → A i (lookup q a)) b) (cb i b)) , (λ b j → bd _ j) , proj₂ sp
  where
  sp = skeleton-product A p q nz (λ i j → vanish (i ∷ p) (j ∷ q))
  cb = coefficient-bound A p q (λ p′ → max p′ q) nz
