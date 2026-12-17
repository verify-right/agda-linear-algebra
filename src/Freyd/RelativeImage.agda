{-# OPTIONS --safe --without-K #-}
-- A presentation of row(B)/(row(B) ∩ row(A)), allowing redundant B.
-- Related: CoqEAL theory/coherent.v, ker_mod and dvd_ker, b08a6cd4.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.RelativeImage {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; semiring; trans; sym; refl; *-cong; +-identityʳ)
open import Matrix.Base semiring
open import Freyd.Kernel R using (WeakKernel)
open import Freyd.RowIntersection R using (module Pullback)
open import Freyd.Presentation semiring using (Obj; obj; Map; map)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Fin.Base using (Fin; zero)
open import Function.Bundles using (_⇔_; mk⇔)
import Level

Through : ∀ {a n p} → Matrix a n → Matrix p n → Set (c Level.⊔ ℓ)
Through {a} {_} {p} A Y = ∃ λ (U : Matrix p a) → U · A ≋ Y

module Relative (wk : WeakKernel) {a b n} (A : Matrix a n) (B : Matrix b n) where
  private module P = Pullback wk B A
  open P public using (generators; preimage; rightCoefficients; agrees)

  presentation : Obj
  presentation = obj b generators preimage

  inclusion : Map presentation (obj n a A)
  inclusion = map B rightCoefficients agrees

  lift : ∀ {p} (U : Matrix p b) → Through A (U · B) → Through preimage U
  lift U (V , eq) with P.factor U V (≋-sym eq)
  ... | L , left , _ = L , left

  realize : ∀ {p} (U : Matrix p b) → Through preimage U → Through A (U · B)
  realize U (L , eq) = (L · rightCoefficients) , ≋-trans (≋-sym (P.preimage-sound L))
    (·-cong {B = B} eq ≋-refl)

  kernel-modulo : ∀ {p} (U : Matrix p b) → Through preimage U ⇔ Through A (U · B)
  kernel-modulo U = mk⇔ (realize U) (lift U)

-- The scalars carrying a single row into row(A) form a finitely generated ideal.
module Multipliers (wk : WeakKernel) {a n} (A : Matrix a n) (Y : Matrix 1 n) where
  private module P = Relative wk A Y

  values : Fin P.generators → Carrier
  values i = P.preimage i zero

  InIdeal : Carrier → Set (c Level.⊔ ℓ)
  InIdeal d = ∃ λ (v : Fin P.generators → Carrier) →
    sum (λ i → v i * values i) ≈ d

  scalar : Carrier → Matrix 1 1
  scalar d _ _ = d

  ideal : ∀ d → InIdeal d ⇔ Through A (scalar d · Y)
  ideal d = mk⇔ (λ (v , e) → P.realize (scalar d)
    ((λ _ → v) , λ { zero zero → e })) (λ h →
      let L , e = P.lift (scalar d) h in L zero , e zero zero)
