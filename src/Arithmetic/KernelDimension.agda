{-# OPTIONS --safe --without-K #-}
-- Dimension counts for integer matrices.
--
--   * Independent columns: a matrix ℤⁿ → ℤᵐ with trivial kernel has n ≤ m            (`independent-≤`).
--   * Full image: if every vector of ℤᵐ has a positive multiple in the image of a
--     matrix ℤⁿ → ℤᵐ, then m ≤ n                                                   (`full-≤`).
--   * Saturation: if A : ℤᵏ → ℤⁿ has trivial kernel and A = J·F is a saturation split
--     through ℤʳ (`Arithmetic.Saturation.Split`), then r = k, so F is square         (`split-square`).
-- The first is the contrapositive of `Arithmetic.PrimitiveKernel.primitive-kernel`: a matrix with
-- more columns than rows has a nonzero kernel vector, read from its Smith form. For the second, a
-- vector x with xᵀF = 0 satisfies d·xᵢ = xᵀ(F·X) = 0 whenever F·X = d·eᵢ, so Fᵀ has trivial kernel.
-- Reference: M. Newman, Integral Matrices, Academic Press 1972, Ch. II (Smith normal form).
module Arithmetic.KernelDimension where

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (Independent)
open import Arithmetic.PrimitiveKernel using (Primitive; primitive-kernel)
open import Arithmetic.Saturation using (Full; Saturated; Split; scale; linear)

private
  zero∤one : ¬ (+ 0 ∣ + 1)
  zero∤one (divides q e) = absurd (trans e (ZP.*-zeroʳ q))
    where
    absurd : ¬ (+ 1 ≡ + 0)
    absurd ()

  not-primitive : ∀ {m n} {A : Matrix m n} → Independent A → ¬ Primitive A
  not-primitive ind x = zero∤one (Primitive.common-divisor x (+ 0) (λ l →
    divides (+ 0) (ind (λ k _ → Primitive.vector x k) (λ i _ → Primitive.kernel x i) l zero)))

-- Independent columns are at most as many as the rows.
independent-≤ : ∀ {m n} (A : Matrix m n) → Independent A → n ℕ.≤ m
independent-≤ A ind = NP.≮⇒≥ (λ lt → not-primitive ind (primitive-kernel A lt))

-- A matrix with full image has independent rows.
full-rows : ∀ {m n} (F : Matrix m n) → Full F → Independent (F ᵀ)
full-rows {m} {n} F full X e i j = coordinate (full (λ k _ → I k i))
  where
  annihilates : X ᵀ · F ≋ O
  annihilates a b = trans (sum-cong-≋ {m} (λ l → ZP.*-comm (X l a) (F l b))) (e b a)
  coordinate : Saturated F (λ k _ → I k i) → X i j ≡ + 0
  coordinate (d , Y , w) = ZP.*-cancelʳ-≡ (X i j) (+ 0) (+ suc d) (trans (sym right-side) left-side)
    where
    E : Matrix m 1
    E k _ = I k i
    left-side : (X ᵀ · scale (+ suc d) E) j zero ≡ + 0
    left-side = trans (·-cong {A = X ᵀ} ≋-refl (≋-sym w) j zero)
      (trans (sym (·-assoc (X ᵀ) F Y j zero))
        (trans (·-cong {B = Y} annihilates ≋-refl j zero)
          (trans (sum-cong-≋ {n} (λ l → ZP.*-zeroˡ (Y l zero))) (sum-zero n))))
    right-side : (X ᵀ · scale (+ suc d) E) j zero ≡ X i j ℤ.* + suc d
    right-side = trans (linear (X ᵀ) (+ suc d) E j zero) (cong (ℤ._* + suc d) (·-identityʳ (X ᵀ) j i))

full-≤ : ∀ {m n} (F : Matrix m n) → Full F → m ℕ.≤ n
full-≤ F full = independent-≤ (F ᵀ) (full-rows F full)

-- The saturation of a lattice with k independent generators has rank k.
split-square : ∀ {n k r} {A : Matrix n k} → Independent A → Split A r → r ≡ k
split-square {A = A} ind s = NP.≤-antisym (full-≤ F full) (independent-≤ F F-independent)
  where
  open Split s
  F-independent : Independent F
  F-independent X e = ind X (≋-trans (·-cong {B = X} (≋-sym factor) ≋-refl)
    (≋-trans (·-assoc J F X) (≋-trans (·-cong {A = J} ≋-refl e) (·-zeroʳ J))))

-- A saturation split with square F.
square-split : ∀ {n k r} {A : Matrix n k} → Independent A → Split A r → Split A k
square-split {A = A} ind s = subst (Split A) (split-square ind s) s
