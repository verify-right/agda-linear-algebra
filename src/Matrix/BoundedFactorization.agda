{-# OPTIONS --safe --without-K #-}
-- BC-5: bounded factorization A = X·Y over ℚ when |A| ≤ H.
--
-- Let A : (1+m) × k with |A r c| ≤ H and some k × k row minor nonzero. Then
--
--   bounded-row-factor : ∃ p x, A r c = Σᵢ x r i · A (p i) c,  |x r i| ≤ 1,  |A (p i) c| ≤ H
--   bounded-col-factor : (A : m × (1+n), same hypotheses on column minors)
--                        ∃ q z, A r c = Σⱼ A r (q j) · z j c,  |z j c| ≤ 1,  |A r (q j)| ≤ H
--
-- i.e. A = X·Y with |X| ≤ H (selected columns of A) and |Y| ≤ 1 (column form), or
-- the transposed factorization with |X| ≤ 1, |Y| ≤ H (row form). The p is a maximal-|det|
-- row selection (`Matrix.MaximalMinor.maximal-rows`) and x is `Matrix.MinorInterpolation.interpolate`.
-- Only inequalities on ℚ are used; the bound on the selected rows is inherited from |A| ≤ H.
-- Reference: Goreinov–Tyrtyshnikov–Zamarashkin, Linear Algebra Appl. 261 (1997), Thm 2.1.
module Matrix.BoundedFactorization where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; ∣_∣; _≤_)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix; sum; sum-cong-≋)
open import Matrix.Determinant Q.+-*-commutativeRing using (det)
open import Matrix.MaximalMinor using (rowsOf; maximal-rows)
open import Matrix.MinorInterpolation using (interpolate)

-- A maximal minor dominating a nonzero one is nonzero.
max-nonzero : ∀ {a b : ℚ} → ∣ b ∣ ≤ ∣ a ∣ → b ≢ 0ℚ → a ≢ 0ℚ
max-nonzero {a} {b} le nzb a0 = nzb (Q.∣p∣≡0⇒p≡0 b
  (Q.≤-antisym (subst (∣ b ∣ ≤_) (subst (λ t → ∣ t ∣ ≡ 0ℚ) (sym a0) refl) le) (Q.0≤∣p∣ b)))

bounded-row-factor : ∀ {m k} (A : Matrix (suc m) k) (H : ℚ) →
  (∀ r c → ∣ A r c ∣ ≤ H) → (∃ λ p₀ → det (rowsOf A p₀) ≢ 0ℚ) →
  ∃ λ (p : Vec (Fin (suc m)) k) → ∃ λ (x : Fin (suc m) → Fin k → ℚ) →
    (∀ r c → sum {k} (λ i → x r i * A (lookup p i) c) ≡ A r c)
    × (∀ r i → ∣ x r i ∣ ≤ 1ℚ) × (∀ i c → ∣ A (lookup p i) c ∣ ≤ H)
bounded-row-factor A H bd (p₀ , nz₀) with maximal-rows A
... | p , max = p , (λ r → proj₁ (I r)) ,
    (λ r c → proj₁ (proj₂ (I r)) c) , (λ r → proj₂ (proj₂ (I r))) , λ i c → bd _ c
  where
  nz = max-nonzero (max p₀) nz₀
  I = λ r → interpolate A p max nz r

-- Column form: apply the row form to the transpose.
private
  tr : ∀ {m n} → Matrix m n → Matrix n m
  tr A c r = A r c

  col-result : ∀ {m n} (A : Matrix m (suc n)) (H : ℚ) (q : Vec (Fin (suc n)) m)
    (x : Fin (suc n) → Fin m → ℚ) →
    (∀ c r → sum {m} (λ j → x c j * tr A (lookup q j) r) ≡ tr A c r) →
    (∀ c j → ∣ x c j ∣ ≤ 1ℚ) → (∀ j r → ∣ tr A (lookup q j) r ∣ ≤ H) →
    ∃ λ (z : Fin m → Fin (suc n) → ℚ) →
      (∀ r c → sum {m} (λ j → A r (lookup q j) * z j c) ≡ A r c)
      × (∀ j c → ∣ z j c ∣ ≤ 1ℚ) × (∀ r j → ∣ A r (lookup q j) ∣ ≤ H)
  col-result {m} A H q x eq xb sb = (λ j c → x c j) ,
    (λ r c → trans (sum-cong-≋ {m} (λ j → Q.*-comm (A r (lookup q j)) (x c j))) (eq c r)) , (λ j c → xb c j) , (λ r j → sb j r)

bounded-col-factor : ∀ {m n} (A : Matrix m (suc n)) (H : ℚ) →
  (∀ r c → ∣ A r c ∣ ≤ H) → (∃ λ q₀ → det (rowsOf (tr A) q₀) ≢ 0ℚ) →
  ∃ λ (q : Vec (Fin (suc n)) m) → ∃ λ (z : Fin m → Fin (suc n) → ℚ) →
    (∀ r c → sum {m} (λ j → A r (lookup q j) * z j c) ≡ A r c)
    × (∀ j c → ∣ z j c ∣ ≤ 1ℚ) × (∀ r j → ∣ A r (lookup q j) ∣ ≤ H)
bounded-col-factor {m} {n} A H bd nz = proj₁ R , col-result A H (proj₁ R) (proj₁ (proj₂ R)) (proj₁ (proj₂ (proj₂ R))) (proj₁ (proj₂ (proj₂ (proj₂ R)))) (proj₂ (proj₂ (proj₂ (proj₂ R))))
  where R = bounded-row-factor {n} {m} (tr A) H (λ c r → bd r c) nz
