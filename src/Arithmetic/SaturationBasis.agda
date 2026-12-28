{-# OPTIONS --safe --without-K #-}
-- The index of a full square integer matrix is its absolute determinant.
--
-- Let F be a k×k integer matrix with a saturation datum `Full F` (every column vector has a positive
-- multiple in the image of F) and let `Index F h` say that ℤᵏ/im F has h classes. Then |det F| = h.
-- For a Smith certificate U F V = D (unimodular U, V) this combines
--   * det F = ± ∏ᵢ Dᵢᵢ        (`Arithmetic.SmithDeterminant.det-smith`),
--   * ∏ᵢ |Dᵢᵢ| = index D       (the pivot recursion of `Arithmetic.MatrixIndex.index`),
--   * uniqueness of the class count (`Group.ExactIndex.order-unique`).
-- Use: if the generators f of a lattice have saturation split f = J·F with F square, then
-- det(F)² = h², the squared index of the lattice in its saturation, which is the integer behind the
-- hypothesis `det M * det M ≡ ι (suc idx)` of `Stuhler.CovolumeTransfer.supermodular-ℕ`.
module Arithmetic.SaturationBasis where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; ∏)
open import Matrix.Corner ZP.+-*-commutativeRing using (corner)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import Arithmetic.Saturation using (Full; Saturated)
open import Arithmetic.MatrixImage (+ 0) using (module Column; module Block)
open Column using (cons; tail)
open import Arithmetic.MatrixIndex using (Index; index; matrix-index; module Change)
open import Arithmetic.SmithDeterminant using (diag; det-smith)
open import Group.ExactIndex using (order-unique)

∏-cong : ∀ {k} {f g : Fin k → ℤ} → (∀ i → f i ≡ g i) → ∏ f ≡ ∏ g
∏-cong {ℕ.zero} e = refl
∏-cong {suc k} e = cong₂ ℤ._*_ (e zero) (∏-cong (λ i → e (suc i)))

-- The product of the absolute diagonal entries of a Smith matrix is its index.
abs-∏ : ∀ {k} {D : Matrix k k} (s : Smith D) → Full D → ∣ ∏ (λ i → D i i) ∣ ≡ index s
abs-∏ (no-rows D) f = refl
abs-∏ (no-cols D) f = refl
abs-∏ {ℕ.zero} (zeros D e) f = refl
abs-∏ {suc k} (zeros D e) f = ⊥-elim (impossible (f (λ _ _ → + 1)))
  where
  impossible : Saturated D (λ _ _ → + 1) → ⊥
  impossible (d , X , w) = bad d (trans (sym vanish) (trans (w zero zero) (ZP.*-identityˡ _)))
    where
    bad : ∀ d → + 0 ≡ + suc d → ⊥
    bad d ()
    vanish : (D · X) zero zero ≡ + 0
    vanish = trans (·-cong {B = X} e ≋-refl zero zero)
      (trans (sum-cong-≋ {suc k} (λ l → ZP.*-zeroˡ (X l zero))) (sum-zero (suc k)))
abs-∏ (pivot d D e dv s) f =
  trans (cong ∣_∣ (cong₂ ℤ._*_ (e zero zero) (∏-cong (λ i → e (suc i) (suc i)))))
    (trans (ZP.abs-* (+ suc d) (∏ (λ i → D i i))) (cong (suc d ℕ.*_) (abs-∏ s smaller)))
  where
  module L = Block (+ suc d) D e
  smaller : Full D
  smaller Y = let c , X , w = f (cons (+ 0) Y) in c , tail X ,
    λ i j → trans (sym (L.split X (suc i) j)) (w (suc i) j)

abs-cases : ∀ x y → x ≡ y ⊎ x ≡ - y → ∣ x ∣ ≡ ∣ y ∣
abs-cases x y (inj₁ e) = cong ∣_∣ e
abs-cases x y (inj₂ e) = trans (cong ∣_∣ e) (ZP.∣-i∣≡∣i∣ y)

-- |det F| is the number of classes of ℤᵏ modulo im F.
abs-det-index : ∀ {k} (F : Matrix k k) {h} → Full F → Index F h → ∣ det F ∣ ≡ h
abs-det-index F full ix = trans det-abs (order-unique ix′ ix)
  where
  r = smith F
  ix′ = matrix-index F full
  det-abs : ∣ det F ∣ ≡ index (Result.normal r)
  det-abs = trans (abs-cases (det F) (∏ (diag F)) (det-smith F))
    (abs-∏ (Result.normal r) (Change.full (Result.equivalent r) full))
