{-# OPTIONS --safe --without-K #-}
-- Bounded interpolation by determinant column (row) replacement over ℚ.
--
-- Let A : (1+m) × k over ℚ and let p select k rows with |det A[p]| maximal among all
-- row selections (`Matrix.MaximalMinor.maximal-rows`) and det A[p] ≠ 0. Then every row
-- r of A is a combination of the selected rows with coefficients of absolute value ≤ 1:
--
--   A r c = Σᵢ xᵢ · A (p i) c,   xᵢ = det A[p with p i replaced by r] / det A[p],  |xᵢ| ≤ 1.
--
-- The coefficients are Cramer's rule (`Matrix.RowCramer.row-combination`). The numerator
-- is the minor of the selection p[i ↦ r], so |numerator| ≤ |det A[p]| by maximality.
-- This is the interpolation step of the bounded factorization A = X·Y with
-- X entries |x| ≤ 1: for a matrix with |A| ≤ H, take Y = rows A[p], |X| ≤ 1 (BC-5).
-- Reference: the classical "maximal volume submatrix" argument; see
--   S. A. Goreinov, E. E. Tyrtyshnikov, N. L. Zamarashkin, "A theory of pseudoskeleton
--   approximations", Linear Algebra Appl. 261 (1997), 1–21, Theorem 2.1.
module Matrix.MinorInterpolation where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Vec.Base using (Vec; lookup; map; tabulate; _[_]≔_)
open import Data.Vec.Properties using (tabulate∘lookup; tabulate-∘; map-[]≔)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; ∣_∣; _≤_; 1/_; ≢-nonZero; nonNegative)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix; sum)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; D)
open import Matrix.RowCramer Q.+-*-commutativeRing using (coefficient; row-combination)
open import Matrix.MaximalMinor using (rowsOf; maximal-rows)

private
  tab : ∀ {m k} (A : Matrix m k) (p : Vec (Fin m) k) → tabulate (rowsOf A p) ≡ map A p
  tab A p = trans (tabulate-∘ A (lookup p)) (cong (map A) (tabulate∘lookup p))

-- Replacing the i-th selected row by row r is the selection p[i ↦ r].
replace-row : ∀ {m k} (A : Matrix m k) (p : Vec (Fin m) k) (i : Fin k) (r : Fin m) →
  (tabulate (rowsOf A p) [ i ]≔ A r) ≡ tabulate (rowsOf A (p [ i ]≔ r))
replace-row A p i r = trans (cong (_[ i ]≔ A r) (tab A p))
  (trans (sym (map-[]≔ A p i)) (sym (tab A (p [ i ]≔ r))))

-- |u·n| ≤ 1 when |n| ≤ |d| and d·u = 1.
bound : ∀ d u n → d * u ≡ 1ℚ → ∣ n ∣ ≤ ∣ d ∣ → ∣ u * n ∣ ≤ 1ℚ
bound d u n du le = begin
  ∣ u * n ∣       ≡⟨ Q.∣p*q∣≡∣p∣*∣q∣ u n ⟩
  ∣ u ∣ * ∣ n ∣   ≤⟨ Q.*-monoˡ-≤-nonNeg ∣ u ∣ {{nonNegative (Q.0≤∣p∣ u)}} le ⟩
  ∣ u ∣ * ∣ d ∣   ≡⟨ sym (Q.∣p*q∣≡∣p∣*∣q∣ u d) ⟩
  ∣ u * d ∣       ≡⟨ cong ∣_∣ (trans (Q.*-comm u d) du) ⟩
  1ℚ              ∎
  where open Q.≤-Reasoning

interpolate : ∀ {m k} (A : Matrix (suc m) k) (p : Vec (Fin (suc m)) k) →
  (∀ p′ → ∣ det (rowsOf A p′) ∣ ≤ ∣ det (rowsOf A p) ∣) → det (rowsOf A p) ≢ 0ℚ → ∀ r →
  ∃ λ x → (∀ c → sum {k} (λ i → x i * A (lookup p i) c) ≡ A r c) × (∀ i → ∣ x i ∣ ≤ 1ℚ)
interpolate {k = k} A p max nz r = coefficient S u (A r) , row-combination S du (A r) , λ i →
  bound d u _ du (subst (λ t → ∣ t ∣ ≤ ∣ d ∣) (sym (cong D (replace-row A p i r))) (max (p [ i ]≔ r)))
  where
  S = rowsOf A p
  d = det S
  u = 1/_ d {{≢-nonZero nz}}
  du : d * u ≡ 1ℚ
  du = Q.*-inverseʳ d {{≢-nonZero nz}}
