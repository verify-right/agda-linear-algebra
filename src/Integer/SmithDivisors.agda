{-# OPTIONS --safe --without-K #-}
-- Determinantal divisors, compare CoqEAL Smith_gcdr_spec.
module Integer.SmithDivisors where

open import Data.Nat.Base using (ℕ; suc; zero; _≤_; s≤s)
open import Data.Fin.Base using (Fin; inject≤; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣n⇒∣m*n)
open import Data.Vec.Base using (map; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘; tabulate∘lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Determinant Z.+-*-commutativeRing using (term; det; det-cong; product-expansion) renaming (D to determinant)
open import Matrix.Determinant.Block Z.+-*-commutativeRing using (det-block)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Matrix.Equivalence Z.+-*-commutativeRing using (certificate; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible)
open import Integer.Smith using (Result; Smith; no-rows; no-cols; zeros; pivot)
open import Integer.SmithPrefix using (prefix; compression; box-div)

private
  variable m n k : ℕ

minor : Matrix m n → (Fin k → Fin m) → (Fin k → Fin n) → Matrix k k
minor A i j u v = A (i u) (j v)

Divides : Matrix m n → ℕ → ℤ → Set
Divides A k d = ∀ i j → d ∣ det (minor {k = k} A i j)

private
  first : k ≤ m → Fin k → Fin m
  first p i = inject≤ i p

  leading : {A : Matrix m n} (s : Smith A) (p : k ≤ m) (q : k ≤ n) →
    det (minor A (first p) (first q)) ≡ + prefix s k
  leading {k = zero} s p q = refl
  leading {k = suc k} (zeros A e) (s≤s p) (s≤s q) =
    trans (det-block (minor A (first (s≤s p)) (first (s≤s q))) (λ i → e _ _))
      (cong (λ x → x * det (minor (λ i j → A (suc i) (suc j)) (first p) (first q))) (e zero zero))
  leading {k = suc k} {A = A} (pivot d B e dv s) (s≤s p) (s≤s q) =
    trans (det-block (minor A (first (s≤s p)) (first (s≤s q))) (λ i → e _ _))
      (trans (cong₂ _*_ (e zero zero) (trans (det-cong
        (λ i j → e (suc (first p i)) (suc (first q j)))) (leading s p q)))
        (sym (Z.pos-* (suc d) (prefix s k))))

  -- Row multilinearity, as in Arithmetic.SmithMinor.rows-div.
  rows : ∀ d (L : Matrix k m) (B : Matrix m k) →
    (∀ (i : Fin k → Fin m) → d ∣ det (λ a → B (i a))) → d ∣ det (L · B)
  rows d L B h = subst (d ∣_) (sym (trans
    (cong determinant (tabulate-∘ (λ row j → sum (λ l → row l * B l j)) L))
    (product-expansion (tabulate L) B)))
    (box-div d (λ v → term (tabulate L) v * determinant (map B v))
      (λ v → ∣n⇒∣m*n (term (tabulate L) v) (subst (λ w → d ∣ determinant w)
        (trans (tabulate-∘ B (lookup v)) (cong (map B) (tabulate∘lookup v))) (h (lookup v)))))

  columns : ∀ d (B : Matrix k n) (R : Matrix n k) →
    (∀ (j : Fin k → Fin n) → d ∣ det (λ a b → B a (j b))) → d ∣ det (B · R)
  columns d B R h = subst (d ∣_) (trans (det-cong (λ i j → sum-cong-≋
    (λ l → Z.*-comm (R l i) (B j l)))) (det-transpose (B · R)))
    (rows d (R ᵀ) (B ᵀ) λ j → subst (d ∣_) (sym (det-transpose (λ a b → B a (j b)))) (h j))

transport : {A : Matrix m n} {d : ℤ} → Divides A k d →
  (L : Matrix k m) (R : Matrix n k) → d ∣ det (L · (A · R))
transport {A = A} {d} h L R = rows d L (A · R) λ i → columns d (λ u → A (i u)) R (h i)

module Divisors {m n} {A : Matrix m n} (r : Result A) where
  open Result r
  private
    U = left-factor equivalent
    V = right-factor equivalent
    X = inverse (left-invertible equivalent)
    Y = inverse (right-invertible equivalent)

    back : X · (D · Y) ≋ A
    back = ≋-trans (·-cong {A = X} ≋-refl (≋-trans (·-cong {B = Y} (≋-sym (certificate equivalent)) ≋-refl)
      (≋-trans (·-assoc (U · A) V Y) (≋-trans (·-cong {A = U · A} ≋-refl (right (right-invertible equivalent)))
        (·-identityʳ (U · A))))))
      (≋-trans (≋-sym (·-assoc X U A)) (≋-trans (·-cong {B = A} (left (left-invertible equivalent)) ≋-refl)
        (·-identityˡ A)))

  divides : ∀ k → Divides A k (+ prefix normal k)
  divides k i j = subst (_ ∣_) (det-cong (λ u v → back (i u) (j v)))
    (compression normal (λ u → X (i u)) (λ a v → Y a (j v)))

  greatest : k ≤ m → k ≤ n → ∀ d → Divides A k d → d ∣ + prefix normal k
  greatest p q d h = subst (d ∣_) (trans (det-cong (λ i j →
    trans (sym (·-assoc U A V (first p i) (first q j))) (certificate equivalent (first p i) (first q j))))
    (leading normal p q)) (transport {A = A} h (λ i → U (first p i)) (λ a j → V a (first q j)))
