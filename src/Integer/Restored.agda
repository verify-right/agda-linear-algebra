{-# OPTIONS --safe --without-K #-}
module Integer.Restored where

open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (all?)
open import Data.Integer.Base using (ℤ; +_; _*_; _+_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m⇒∣m*n; ∣⇒∣ᵤ)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Equivalence Z.+-*-commutativeRing using (left-factor; right; inverse; right-factor; right-invertible; certificate; left; left-invertible)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-mul; det-cong; ∏)
open import Integer.ColumnBudget using (columns)
open import Integer.Smith using (Result; ∣-sum)

private
  shuffle : ∀ a b c x y → (a + b) * c + (x + y) ≡ a * c + x + (b * c + y)
  shuffle = solve-∀

  split : ∀ {n} (x y z : Fin n → ℤ) →
    sum (λ i → (x i + y i) * z i) ≡ sum (λ i → x i * z i) + sum (λ i → y i * z i)
  split {zero} x y z = refl
  split {suc n} x y z = trans (cong (λ w → (x zero + y zero) * z zero + w)
    (split (λ i → x (suc i)) (λ i → y (suc i)) (λ i → z (suc i))))
    (shuffle (x zero) (y zero) (z zero) (sum {n} (λ i → x (suc i) * z (suc i)))
      (sum {n} (λ i → y (suc i) * z (suc i))))

-- Each zero Smith column contributes one full modulus after correction.
module Restore {n} (A G : Matrix n n) (s : Result A) (d : ℤ)
  (multiple : ∀ i j → d ∣ G i j) where
  open Result s
  B : Matrix n n
  B i j = A i j + G i j
  private
    V = right-factor equivalent
    U = left-factor equivalent
    X = inverse (left-invertible equivalent)
    W = inverse (right-invertible equivalent)
    back : X · D ≋ A · V
    back = ≋-trans (·-cong {A = X} ≋-refl (≋-sym (certificate equivalent)))
      (≋-trans (≋-sym (·-assoc X (U · A) V))
        (·-cong {B = V} (≋-trans (≋-sym (·-assoc X U A))
          (≋-trans (·-cong {B = A} (left (left-invertible equivalent)) ≋-refl)
            (·-identityˡ A))) ≋-refl))
    test = λ j → all? (λ i → D i j Z.≟ + 0)

  weight : Fin n → ℤ
  weight j with test j
  ... | yes _ = d
  ... | no _ = + 1

  entry : ∀ i j → weight j ∣ (B · V) i j
  entry i j with test j
  ... | no _ = divides ((B · V) i j) (sym (Z.*-identityʳ ((B · V) i j)))
  ... | yes h = subst (d ∣_) (sym e) (∣-sum d (λ l → G i l * V l j)
    (λ l → ∣m⇒∣m*n (V l j) (multiple i l)))
    where
    z : (A · V) i j ≡ + 0
    z = trans (sym (back i j)) (trans (sum-cong-≋ {n} (λ l →
      trans (cong (X i l *_) (h l)) (Z.*-zeroʳ (X i l)))) (sum-zero n))
    e : (B · V) i j ≡ (G · V) i j
    e = trans (split (A i) (G i) (λ l → V l j))
      (trans (cong (λ a → a + (G · V) i j) z) (Z.+-identityˡ _))

  budget : ∏ weight ∣ det B
  budget = subst (∏ weight ∣_) (trans (sym (det-mul (B · V) W))
    (det-cong (≋-trans (·-assoc B V W) (≋-trans
      (·-cong {A = B} ≋-refl (right (right-invertible equivalent))) (·-identityʳ B)))))
    (∣m⇒∣m*n (det W) (columns (B · V) weight entry))

  lower : det B ≢ + 0 → ∣ ∏ weight ∣ N.≤ ∣ det B ∣
  lower ne = ND.∣⇒≤ {{N.≢-nonZero (λ e → ne (Z.∣i∣≡0⇒i≡0 e))}} (∣⇒∣ᵤ budget)
