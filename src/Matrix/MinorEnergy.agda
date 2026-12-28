{-# OPTIONS --safe --without-K #-}
-- Energy bounds for a minor in Theorem 2.1 of Arithmetic tensor geometry.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
module Matrix.MinorEnergy where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; punchIn; punchOut)
open import Data.Fin.Properties using (punchOut-injective; punchIn-punchOut; suc-injective; _≟_)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (sum-remove)
open import Algebra.RationalAMGM using (ν; ν-+; qsum; qsum-cong)
open import Algebra.RationalOrder using (square-nonneg)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (I; delta-left)
open import Matrix.Determinant Q.+-*-commutativeRing using (det)
open import Matrix.Determinant.Transpose Q.+-*-commutativeRing using (det-transpose)
open import Matrix.FrobeniusTriangle using (Mat; frob; qsum-nonneg)
open import Arithmetic.RationalRankFactor using (I-diag; I-off; right-inverse)

private
  variable m n r s : ℕ

  Inj : (Fin m → Fin n) → Set
  Inj f = ∀ {i j} → f i ≡ f j → i ≡ j

  mono : {x y : Fin m → ℚ} → (∀ i → x i ≤ y i) → qsum x ≤ qsum y
  mono {zero} h = Q.≤-refl
  mono {suc m} h = Q.+-mono-≤ (h zero) (mono (h ∘ suc))

-- Remove the first selected index from both sums.
qsum-injection : (f : Fin m → Fin n) → Inj f → (x : Fin n → ℚ) →
  (∀ i → 0ℚ ≤ x i) → qsum (x ∘ f) ≤ qsum x
qsum-injection {zero} f inj x nn = qsum-nonneg x nn
qsum-injection {suc m} {zero} f inj x nn = ⊥-elim (impossible (f zero))
  where
  impossible : Fin 0 → Data.Empty.⊥
  impossible ()
qsum-injection {suc m} {suc n} f inj x nn =
  Q.≤-trans (Q.+-mono-≤ (Q.≤-refl {x = x (f zero)}) rest)
    (Q.≤-reflexive (sym (sum-remove {i = f zero} x)))
  where
  apart : ∀ i → f zero ≢ f (suc i)
  apart i eq = zero≢suc (inj eq)
    where
    zero≢suc : zero ≢ suc i
    zero≢suc ()
  tail : Fin m → Fin n
  tail i = punchOut (apart i)
  tail-inj : Inj tail
  tail-inj {i} {j} eq = suc-injective (inj (punchOut-injective (apart i) (apart j) eq))
  rest : qsum (λ i → x (f (suc i))) ≤ qsum (x ∘ punchIn (f zero))
  rest = Q.≤-trans
    (Q.≤-reflexive (qsum-cong (λ i → cong x (sym (punchIn-punchOut (apart i))))))
    (qsum-injection tail tail-inj (x ∘ punchIn (f zero)) (nn ∘ punchIn (f zero)))

frob-reindex : (f : Fin r → Fin m) (g : Fin s → Fin n) → Inj f → Inj g →
  (A : Mat m n) → frob (λ i j → A (f i) (g j)) ≤ frob A
frob-reindex {m = m} {n = n} f g hf hg A = Q.≤-trans
  (mono (λ i → qsum-injection g hg (sq (f i)) (nn (f i))))
  (qsum-injection f hf (λ i → qsum (sq i)) (λ i → qsum-nonneg (sq i) (nn i)))
  where
  sq : Mat m n
  sq i j = A i j * A i j
  nn : ∀ i j → 0ℚ ≤ sq i j
  nn i j = square-nonneg (A i j)

ones : ∀ k → qsum {k} (λ _ → 1ℚ) ≡ ν k
ones zero = refl
ones (suc k) = trans (cong (1ℚ +_) (ones k)) (sym (ν-+ 1 k))

-- The selected row and column sets need not agree. Each row contributes at most one.
frob-I-reindex : (f : Fin r → Fin n) (g : Fin s → Fin n) → Inj g →
  frob (λ i j → I (f i) (g j)) ≤ ν r
frob-I-reindex {r} f g hg = Q.≤-trans (mono row) (Q.≤-reflexive (ones r))
  where
  row : ∀ i → qsum (λ j → I (f i) (g j) * I (f i) (g j)) ≤ 1ℚ
  row i = Q.≤-trans
    (qsum-injection g hg (λ j → I (f i) j * I (f i) j) (λ j → square-nonneg (I (f i) j)))
    (Q.≤-reflexive (trans (delta-left (f i) (I (f i))) (I-diag (f i))))

-- Equal row indices would give equal rows of the identity after right multiplication.
minor-rows : (A : Mat m n) (f : Fin s → Fin m) (g : Fin s → Fin n) →
  det (λ i j → A (f i) (g j)) ≢ 0ℚ → Inj f
minor-rows A f g nz {i} {j} eq with i ≟ j
... | yes e = e
... | no ne = let N , inv = right-inverse (λ a b → A (f a) (g b)) nz in
  ⊥-elim (Q.1≢0 (trans (sym (I-diag i)) (trans (sym (inv i i))
    (trans (cong (λ a → qsum (λ k → A a (g k) * N k i)) eq)
      (trans (inv j i) (I-off (ne ∘ sym)))))))

minor-cols : (A : Mat m n) (f : Fin s → Fin m) (g : Fin s → Fin n) →
  det (λ i j → A (f i) (g j)) ≢ 0ℚ → Inj g
minor-cols A f g nz = minor-rows (λ i j → A j i) g f
  (λ e → nz (trans (sym (det-transpose (λ i j → A (f i) (g j)))) e))
