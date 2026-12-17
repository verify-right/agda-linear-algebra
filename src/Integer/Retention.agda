{-# OPTIONS --safe --without-K #-}
module Integer.Retention where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; _*_; _≤_; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
private R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing
open import Matrix.Kronecker R
open import Matrix.Frobenius R

private
  square : ∀ x → + 0 ≤ x * x
  square (+ zero) = +≤+ z≤n
  square (+ suc n) = +≤+ z≤n
  square -[1+ n ] = +≤+ z≤n

  mono : ∀ {n} (f g : Fin n → ℤ) → (∀ i → f i ≤ g i) → sum f ≤ sum g
  mono {zero} f g h = Z.≤-refl
  mono {suc n} f g h = Z.+-mono-≤ (h zero)
    (mono (λ i → f (suc i)) (λ i → g (suc i)) (λ i → h (suc i)))

  dot : ∀ {n} → (Fin n → ℤ) → (Fin n → ℤ) → ℤ
  dot x y = sum λ i → x i * y i


  step : ∀ x y d c a → x * x + (d + (c + c) - a) ≡
    (x - y) * (x - y) + d + (x * y + c + (x * y + c)) - (y * y + a)
  step = solve-∀

  expand : ∀ {n} (x y : Fin n → ℤ) →
    dot x x ≡ dot (λ i → x i - y i) (λ i → x i - y i) + (dot x y + dot x y) - dot y y
  expand {zero} x y = refl
  expand {suc n} x y = trans (cong (λ z → x zero * x zero + z) (expand u v))
    (step (x zero) (y zero) (dot w w) (dot u v) (dot v v))
    where
    u = λ i → x (suc i)
    v = λ i → y (suc i)
    w = λ i → u i - v i

  simplify : ∀ d a → d + (a + a) - a ≡ d + a
  simplify = solve-∀

  row : ∀ {n} (x y : Fin n → ℤ) → dot x y ≡ dot y y → dot y y ≤ dot x x
  row {n} x y h = subst (dot y y ≤_) (sym e)
    (subst (_≤ dot w w + dot y y) (Z.+-identityˡ _) (Z.+-monoˡ-≤ (dot y y) pos))
    where
    w = λ i → x i - y i
    pos : + 0 ≤ dot w w
    pos = subst (_≤ dot w w) (sum-zero n)
      (mono (λ _ → + 0) (λ i → w i * w i) (λ i → square (w i)))
    e : dot x x ≡ dot w w + dot y y
    e = trans (expand x y) (trans (cong (λ c → dot w w + (c + c) - dot y y) h)
      (simplify (dot w w) (dot y y)))

-- E is the scaled residual, K the scaled kernel projector.
-- Only the diagonal of EKᵀ = KKᵀ = dK is required.
retention : ∀ {n} (E K : Matrix n n) d k →
  (∀ i → (E · K ᵀ) i i ≡ d * K i i) →
  (∀ i → (K · K ᵀ) i i ≡ d * K i i) →
  tr K ≡ d * + k → d * (d * + k) ≤ energy E
retention E K d k h g t = subst (_≤ energy E) e
  (mono (λ i → dot (K i) (K i)) (λ i → dot (E i) (E i))
    (λ i → row (E i) (K i) (trans (h i) (sym (g i)))))
  where
  e : energy K ≡ d * (d * + k)
  e = trans (sum-cong-≋ g) (trans (sym (*-distribˡ-sum d (λ i → K i i))) (cong (d *_) t))
