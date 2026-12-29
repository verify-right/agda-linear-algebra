{-# OPTIONS --safe --without-K #-}
-- Work with the transpose so that the first-row Laplace expansion applies.
module Matrix.IncidenceMinors where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; punchIn; toℕ)
open import Data.Fin.Properties using (punchIn-injective; any?; _≟_)
open import Data.Fin.Permutation.Components using (transpose; transpose-inverse; transpose[i,j,i]≡j)
open import Data.Integer.Base using (ℤ; -_; _+_; _*_; 0ℤ; 1ℤ)
open import Data.Integer.Properties as Z using (+-*-commutativeRing; *-identityˡ; *-identityʳ; *-zeroʳ; *-zeroˡ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
private
  R = +-*-commutativeRing
  module C = CommutativeRing R
  variable m n : ℕ

import Data.Fin.Permutation as Perm
open import Relation.Nullary.Decidable using (¬?; decidable-stable)
open import Algebra.Properties.CommutativeMonoid.Sum C.+-commutativeMonoid using (sum-permute; ∑-distrib-+)
open import Matrix.Ring C.ring using (sum-neg)
open import Matrix.Base C.semiring using (Matrix; I; _·_; sum; sum-zero; sum-cong-≋)
open import Matrix.Determinant R using (det; det-cong; det-identity; det-mul)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.DeterminantReindex R using (det-reindex)
open import Matrix.LaplaceFirstRow R using (minor; ep; det-first-row)

data Small : ℤ → Set where
  neg : Small (- 1ℤ)
  nil : Small 0ℤ
  pos : Small 1ℤ

private
  flip : ∀ {x} → Small x → Small (- x)
  flip neg = pos
  flip nil = nil
  flip pos = neg

  mul : ∀ {x y} → Small x → Small y → Small (x * y)
  mul {y = y} neg h = subst Small (trans (cong (-_) (sym (*-identityˡ y))) (Z.neg-distribˡ-* 1ℤ y)) (flip h)
  mul {y = y} nil h = subst Small (sym (*-zeroˡ y)) nil
  mul {y = y} pos h = subst Small (sym (*-identityˡ y)) h

  sign : ∀ k → Small (ep k)
  sign N.zero = pos
  sign (N.suc k) = flip (sign k)

  single : (f : Fin n → ℤ) (i : Fin n) → (∀ j → j ≢ i → f j ≡ 0ℤ) → sum f ≡ f i
  single {N.suc n} f zero h = trans (cong (f zero +_)
    (trans (sum-cong-≋ (λ j → h (suc j) (λ ()))) (sum-zero n))) (Z.+-identityʳ (f zero))
  single f (suc i) h = trans (cong₂ _+_ (h zero (λ ()))
    (single (λ j → f (suc j)) i (λ j ne → h (suc j) (λ e → ne (Data.Fin.Properties.suc-injective e)))))
    (Z.+-identityˡ (f (suc i)))

  lap : (A : Matrix (N.suc n) (N.suc n)) (i : Fin (N.suc n)) →
    (∀ j → j ≢ i → A zero j ≡ 0ℤ) →
    det A ≡ ep (toℕ i) * (A zero i * det (minor i A))
  lap A i h = trans (det-first-row A)
    (single (λ j → ep (toℕ j) * (A zero j * det (minor j A))) i λ j ne →
      trans (cong (ep (toℕ j) *_) (trans (cong (_* det (minor j A)) (h j ne))
        (*-zeroˡ (det (minor j A))))) (*-zeroʳ (ep (toℕ j))))

  -- Right multiplication replaces column zero by the sum of all columns.
  collect : Matrix (N.suc n) (N.suc n)
  collect i zero = 1ℤ
  collect i (suc j) = I i (suc j)

  unit : det (collect {n}) ≡ 1ℤ
  unit {n} = trans (lap (collect {n}) zero (λ { zero ne → ⊥-elim (ne refl) ; (suc _) _ → refl }))
    (trans (*-identityˡ (1ℤ * det (I {n}))) (trans (*-identityˡ (det (I {n}))) (det-identity n)))

  dependent : (A : Matrix (N.suc n) (N.suc n)) → (∀ i → sum (A i) ≡ 0ℤ) → det A ≡ 0ℤ
  dependent {n} A h = trans (sym (*-identityʳ (det A)))
    (trans (cong (det A *_) (sym (unit {n})))
    (trans (sym (det-mul A collect))
    (trans (sym (det-transpose (A · collect)))
    (trans (lap B zero (λ j _ → z j))
      (trans (cong (1ℤ *_) (trans (cong (_* det (minor zero B)) (z zero))
        (*-zeroˡ (det (minor zero B))))) (*-zeroʳ 1ℤ))))))
    where
    B : Matrix (N.suc n) (N.suc n)
    B i j = (A · collect) j i
    z : ∀ j → B zero j ≡ 0ℤ
    z j = trans (sum-cong-≋ (λ i → *-identityʳ (A j i))) (h j)

Injection : (Fin m → Fin n) → Set
Injection f = ∀ {i j} → f i ≡ f j → i ≡ j

-- On every subset of vertices the column balances or has a single signed entry.
Column : (Fin m → ℤ) → Set
Column {m} f = ∀ {k} (v : Fin k → Fin m) → Injection v →
  (sum (λ i → f (v i)) ≡ 0ℤ) ⊎
  ∃ λ i → Small (f (v i)) × (∀ j → j ≢ i → f (v j) ≡ 0ℤ)

private
  restrict : (f : Fin m → ℤ) → Column f → (v : Fin n → Fin m) → Injection v → Column (λ i → f (v i))
  restrict f h v iv w iw = h (λ i → v (w i)) (λ e → iw (iv e))

  square : (A : Matrix n n) → (∀ i → Column (A i)) → Small (det A)
  square {N.zero} A h = subst Small (sym (trans
    (det-cong {M = A} {N = I} (λ ())) (det-identity 0))) pos
  square {N.suc n} A h with any? (λ i → ¬? (sum (A i) Z.≟ 0ℤ))
  ... | no none = subst Small (sym (dependent A (λ i → decidable-stable
    (sum (A i) Z.≟ 0ℤ) (λ ne → none (i , ne))))) nil
  ... | yes (r , ne) = subst Small (det-reindex σ inj A) (first (h (σ zero) σ inj))
    where
    σ = transpose zero r
    inj : Injection σ
    inj {i} {j} e = trans (sym (transpose-inverse r zero {i}))
      (trans (cong (transpose r zero) e) (transpose-inverse r zero {j}))
    B : Matrix (N.suc n) (N.suc n)
    B i j = A (σ i) (σ j)
    first : (sum (B zero) ≡ 0ℤ) ⊎
      (∃ λ i → Small (B zero i) × (∀ j → j ≢ i → B zero j ≡ 0ℤ)) → Small (det B)
    first (inj₁ z) = ⊥-elim (ne (trans (sym (cong (λ i → sum (A i)) (transpose[i,j,i]≡j zero r)))
      (trans (sum-permute (A (σ zero)) (Perm.transpose zero r)) z)))
    first (inj₂ (i , s , off)) = subst Small (sym (lap B i off))
      (mul (sign (toℕ i)) (mul s (square (minor i B) λ j →
        restrict (A (σ (suc j))) (h (σ (suc j))) (λ k → σ (punchIn i k))
          (λ {x} {y} e → punchIn-injective i x y (inj e)))))

minors : (A : Matrix m n) → (∀ j → Column (λ i → A i j)) →
  ∀ {k} (v : Fin k → Fin m) → Injection v → (e : Fin k → Fin n) →
  Small (det (λ i j → A (v i) (e j)))
minors A h v iv e = subst Small (det-transpose (λ i j → A (v i) (e j)))
  (square (λ i j → A (v j) (e i)) λ i → restrict (λ j → A j (e i)) (h (e i)) v iv)

δ : Fin m → Fin m → ℤ
δ i j with i ≟ j
... | yes _ = 1ℤ
... | no _ = 0ℤ

hit : ∀ {i j : Fin m} → i ≡ j → δ i j ≡ 1ℤ
hit {i = i} refl with i ≟ i
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

miss : ∀ {i j : Fin m} → i ≢ j → δ i j ≡ 0ℤ
miss {i = i} {j} ne with i ≟ j
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

private
  signed : (x y : Fin m) → Column (λ i → δ i x + (- δ i y))
  signed x y {k} v iv = classify (any? (λ i → v i ≟ x)) (any? (λ i → v i ≟ y))
    where
    at : ∀ z i → v i ≡ z → sum (λ j → δ (v j) z) ≡ 1ℤ
    at z i e = trans (single (λ j → δ (v j) z) i (λ j ne → miss λ p → ne (iv (trans p (sym e))))) (hit e)
    classify : Relation.Nullary.Dec (∃ λ i → v i ≡ x) → Relation.Nullary.Dec (∃ λ i → v i ≡ y) →
      (sum (λ i → δ (v i) x + (- δ (v i) y)) ≡ 0ℤ) ⊎
      ∃ λ i → Small (δ (v i) x + (- δ (v i) y)) ×
        (∀ j → j ≢ i → δ (v j) x + (- δ (v j) y) ≡ 0ℤ)
    classify (yes (i , e)) (yes (j , f)) = inj₁
      (trans (∑-distrib-+ (λ l → δ (v l) x) (λ l → - δ (v l) y))
        (trans (cong₂ _+_ (at x i e) (trans (sum-neg (λ l → δ (v l) y)) (cong (-_) (at y j f)))) refl))
    classify (no nx) (no ny) = inj₁ (trans (sum-cong-≋ λ j →
      cong₂ _+_ (miss (λ p → nx (j , p))) (cong (-_) (miss (λ p → ny (j , p))))) (sum-zero k))
    classify (yes (i , e)) (no ny) = inj₂ (i ,
      subst Small (sym (cong₂ _+_ (hit e) (cong (-_) (miss (λ p → ny (i , p)))))) pos ,
      λ j ne → cong₂ _+_ (miss (λ p → ne (iv (trans p (sym e))))) (cong (-_) (miss (λ p → ny (j , p)))))
    classify (no nx) (yes (i , e)) = inj₂ (i ,
      subst Small (sym (cong₂ _+_ (miss (λ p → nx (i , p))) (cong (-_) (hit e)))) neg ,
      λ j ne → cong₂ _+_ (miss (λ p → nx (j , p))) (cong (-_) (miss (λ p → ne (iv (trans p (sym e)))))))

-- Re-exports of the private helpers, for clients that build further incidence-like matrices.
Small-neg : ∀ {x} → Small x → Small (- x)
Small-neg = flip

Small-mul : ∀ {x y} → Small x → Small y → Small (x * y)
Small-mul = mul

Small-sign : ∀ k → Small (ep k)
Small-sign = sign

incidence : (Fin n → Fin m) → (Fin n → Fin m) → Matrix m n
incidence src dst i j = δ i (dst j) + (- δ i (src j))

incidence-minors : (src dst : Fin n → Fin m) →
  ∀ {k} (v : Fin k → Fin m) → Injection v → (e : Fin k → Fin n) →
  Small (det (λ i j → incidence src dst (v i) (e j)))
incidence-minors src dst = minors (incidence src dst) (λ j → signed (dst j) (src j))
