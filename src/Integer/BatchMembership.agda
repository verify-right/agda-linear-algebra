{-# OPTIONS --safe --without-K #-}
-- A single positive multiplier for all columns, with a matrix of lifts.
module Integer.BatchMembership where

open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.Fin.Properties using (all?)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.ImageMembership using (compute-period; module Period)
open import Freyd.ColumnImage Z.+-*-commutativeRing using (Image)

private
  variable m n p : ℕ

scaled : ℤ → Matrix m p → Matrix m p
scaled d B i j = B i j * d

linear : (A : Matrix m n) (d : ℤ) (X : Matrix n p) → A · scaled d X ≋ scaled d (A · X)
linear A d X i j = trans (sum-cong-≋ (λ l → sym (Z.*-assoc (A i l) (X l j) d)))
  (sym (*-distribʳ-sum d (λ l → A i l * X l j)))

column : Matrix m p → Fin p → Matrix m 1
column B j i _ = B i j

Bounded : Matrix m n → Matrix m p → Set
Bounded A B = ∃ λ d → Image A (scaled (+ suc d) B)

private
  enlarge : (A : Matrix m n) (B : Matrix m p) (d e : ℤ) →
    Image A (scaled d B) → Image A (scaled (d * e) B)
  enlarge A B d e (X , eq) = scaled e X , λ i j →
    trans (linear A e X i j) (trans (cong (_* e) (eq i j)) (Z.*-assoc (B i j) d e))

combine : (A : Matrix m n) (B : Matrix m p) →
  (∀ j → Bounded A (column B j)) → Bounded A B
combine {p = N.zero} A B h = 0 , O , λ _ ()
combine {n = n} {p = suc p} A B h with h zero | combine A (λ i j → B i (suc j)) (λ j → h (suc j))
... | d , x | e , xs = (e N.+ d N.* suc e) , X , hit
  where
  D = + suc d
  E = + suc e
  C = + (suc d N.* suc e)
  first : Image A (scaled C (column B zero))
  first = subst (λ u → Image A (scaled u (column B zero))) (sym (Z.pos-* (suc d) (suc e)))
    (enlarge A (column B zero) D E x)
  rest : Image A (scaled C (λ i j → B i (suc j)))
  rest = subst (λ u → Image A (scaled u (λ i j → B i (suc j))))
    (trans (Z.*-comm E D) (sym (Z.pos-* (suc d) (suc e))))
    (enlarge A (λ i j → B i (suc j)) E D xs)
  X : Matrix n (suc p)
  X i zero = proj₁ first i zero
  X i (suc j) = proj₁ rest i j
  hit : A · X ≋ scaled C B
  hit i zero = proj₂ first i zero
  hit i (suc j) = proj₂ rest i j

bounded? : (A : Matrix m n) (B : Matrix m p) → Dec (Bounded A B)
bounded? {p = p} A B = finish (all? {n = p} (λ j → Period.saturation? (compute-period A (column B j))))
  where
  finish : Dec (∀ j → Bounded A (column B j)) → Dec (Bounded A B)
  finish (yes h) = yes (combine A B h)
  finish (no ne) = no λ { (d , X , eq) → ne λ j → d , column X j , λ i _ → eq i j }

-- Transporting a common denominator through an arbitrary linear combination.
apply : (A : Matrix m n) (B : Matrix m p) → Bounded A B →
  ∀ {r} (Y : Matrix p r) → Bounded A (B · Y)
apply A B (k , X , eq) Y = k , X · Y , λ i j →
  trans (sym (·-assoc A X Y i j)) (trans (·-cong {B = Y} eq ≋-refl i j)
    (trans (sum-cong-≋ (λ l → trans (Z.*-assoc (B i l) d (Y l j))
      (cong (B i l *_) (Z.*-comm d (Y l j))))) (linear B d Y i j)))
  where d = + suc k
