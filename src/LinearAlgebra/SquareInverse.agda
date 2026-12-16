{-# OPTIONS --safe --without-K #-}
-- Over a commutative ring a one-sided inverse of a square matrix is two-sided:  B·A = I ⇒ A·B = I.
-- Proof: det B · det A = det (B·A) = 1 (`Matrix.Determinant.det-mul`), so A has a right inverse C
-- (`UnitTriangularInverse.det-unit-inverse`), and B = B·(A·C) = (B·A)·C = C.
-- Source use: `Arithmetic.MultiplicityFootprint.Ui-U` is a left inverse; this gives U·Ui = I (footprint realisation).
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.SquareInverse {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; 1#; refl; sym; trans; semiring; *-comm)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ)
open import Matrix.Determinant R using (det; det-mul; det-identity; det-cong)
open import LinearAlgebra.UnitTriangularInverse R using (det-unit-inverse)
open import Data.Product.Base using (_,_; proj₁; proj₂)

left⇒right : ∀ {n} (A B : Matrix n n) → B · A ≋ I → A · B ≋ I
left⇒right {n} A B BA = ≋-trans {n} {n} (·-cong {n} {n} {n} {A} {A} {B} {C} (≋-refl {n} {n} {A}) B≡C) AC
  where
  detAB : det A * det B ≈ 1#
  detAB = trans (*-comm _ _) (trans (sym (det-mul B A)) (trans (det-cong BA) (det-identity n)))
  inv = det-unit-inverse A (det B) detAB
  C : Matrix n n
  C = proj₁ inv
  AC : A · C ≋ I
  AC = proj₂ inv
  B≡C : B ≋ C
  B≡C = ≋-trans {n} {n} (≋-sym {n} {n} (·-identityʳ B))
    (≋-trans {n} {n} (·-cong {n} {n} {n} {B} {B} {I} {A · C} (≋-refl {n} {n} {B}) (≋-sym {n} {n} AC))
      (≋-trans {n} {n} (≋-sym {n} {n} (·-assoc B A C)) (≋-trans {n} {n} (·-cong {n} {n} {n} {B · A} {I} {C} {C} BA (≋-refl {n} {n} {C})) (·-identityˡ C))))
