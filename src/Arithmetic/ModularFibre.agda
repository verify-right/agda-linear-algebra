{-# OPTIONS --safe --without-K #-}
-- A fibre modulo q consists of solutions to AX = Y + qZ.
-- Multiple right-hand sides and empty matrices are allowed.
open import Data.Integer.Base using (ℤ; _+_; _*_)
module Arithmetic.ModularFibre (q : ℤ) where

import Data.Integer.Properties as P
open import Algebra.Bundles using (CommutativeRing)
private
  R = CommutativeRing.semiring P.+-*-commutativeRing
open import Algebra.Properties.Semiring.Sum R using (∑-distrib-+)
open import Matrix.Base R
open import Matrix.Equivalence P.+-*-commutativeRing
  using (Equivalent; Invertible; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (trans; sym; cong; _≡_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

infix 4 _≈_
_≈_ : ∀ {m n} → Matrix m n → Matrix m n → Set
_≈_ {m} {n} X Y = ∃ λ (Z : Matrix m n) → X ≋ (λ i j → Y i j + q * Z i j)

multiply : ∀ {m n k} (A : Matrix m n) {X Y : Matrix n k} → X ≈ Y → A · X ≈ A · Y
multiply A {X} {Y} (Z , e) = A · Z , λ i j →
  trans (sum-cong-≋ (λ l → trans (cong (A i l *_) (e l j)) (factor (A i l) (Y l j) (Z l j) q)))
    (trans (∑-distrib-+ (λ l → A i l * Y l j) (λ l → q * (A i l * Z l j)))
      (cong ((A · Y) i j +_) (sym (*-distribˡ-sum q (λ l → A i l * Z l j)))))
  where
  factor : ∀ a y z d → a * (y + d * z) ≡ a * y + d * (a * z)
  factor = solve-∀

replace : ∀ {m n} {X X′ Y Y′ : Matrix m n} → X ≋ X′ → Y ≋ Y′ → X ≈ Y → X′ ≈ Y′
replace x y (Z , e) = Z , λ i j → trans (sym (x i j)) (trans (e i j) (cong (_+ q * Z i j) (y i j)))

cancel : ∀ {m n} {U : Matrix m m} → Invertible U → {X Y : Matrix m n} → U · X ≈ U · Y → X ≈ Y
cancel {U = U} u {X} {Y} p = replace (undo X) (undo Y) (multiply (inverse u) p)
  where
  undo : ∀ W → inverse u · (U · W) ≋ W
  undo W = ≋-trans (≋-sym (·-assoc (inverse u) U W))
    (≋-trans (·-cong (left u) ≋-refl) (·-identityˡ W))

module Transport {m n} {A D : Matrix m n} (s : Equivalent A D) where
  private
    U = left-factor s
    V = right-factor s
    v = right-invertible s

  square : ∀ {k} (X : Matrix n k) → D · X ≋ U · (A · (V · X))
  square X = ≋-trans (·-cong (≋-sym (certificate s)) ≋-refl)
    (≋-trans (·-assoc (U · A) V X) (·-assoc U A (V · X)))

  from-diagonal : ∀ {k} (X : Matrix n k) (Y : Matrix m k) →
    D · X ≈ U · Y → A · (V · X) ≈ Y
  from-diagonal X Y p = cancel (left-invertible s) {A · (V · X)} {Y} (replace {Y = U · Y} (square X) ≋-refl p)

  from-to : ∀ {k} (X : Matrix n k) → V · (inverse v · X) ≋ X
  from-to X = ≋-trans (≋-sym (·-assoc V (inverse v) X))
    (≋-trans (·-cong (right v) ≋-refl) (·-identityˡ X))

  to-from : ∀ {k} (X : Matrix n k) → inverse v · (V · X) ≋ X
  to-from X = ≋-trans (≋-sym (·-assoc (inverse v) V X))
    (≋-trans (·-cong (left v) ≋-refl) (·-identityˡ X))

  to-diagonal : ∀ {k} (X : Matrix n k) (Y : Matrix m k) →
    A · X ≈ Y → D · (inverse v · X) ≈ U · Y
  to-diagonal X Y p = replace {Y = U · Y} (≋-sym (≋-trans (square (inverse v · X))
    (·-cong {A = U} ≋-refl (·-cong {A = A} ≋-refl (from-to X))))) ≋-refl (multiply U p)
