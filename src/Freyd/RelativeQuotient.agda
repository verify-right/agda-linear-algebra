{-# OPTIONS --safe --without-K #-}
-- Quotient a relative image by lifted rows, or impose the rows first.
-- Compare CoqEAL fpmod.v homology_alt_pres and homology_dvd.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.RelativeQuotient {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring; trans; sym; refl; +-cong; +-assoc; +-identityʳ; -‿inverseˡ)
open import Matrix.Base semiring
open import Freyd.Kernel R using (WeakKernel; split-product; hcat-product; hcat; colL; colR; neg-cancelˡ)
open import Freyd.RelativeImage R using (Through; module Relative)
open import Freyd.Cokernel semiring using (stack)
open import Freyd.Presentation semiring using (_⊞_; ·-distribʳ-⊞)
open import Freyd.RingBridge R using (negM)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔)

module Compare (wk : WeakKernel) {a b n t} (A : Matrix a n) (B : Matrix b n)
               (T : Matrix t b) (F : Matrix t n) (tx : T · B ≋ F) where
  private
    module P = Relative wk A B
    module Q = Relative wk (stack A F) B

  standard = stack P.preimage T
  alternative = Q.preimage

  push : ∀ {p} (U : Matrix p b) → Through standard U → Through alternative U
  push U (M , e) = Q.lift U (hcat V H , proof)
    where
    L = colL {p = P.generators} M
    H = colR {p = P.generators} M
    V = L · P.rightCoefficients
    proof : hcat V H · stack A F ≋ U · B
    proof i j = trans (hcat-product V H A F i j)
      (trans (+-cong (trans (·-assoc L P.rightCoefficients A i j)
        (trans (·-cong {A = L} ≋-refl (≋-sym P.agrees) i j) (sym (·-assoc L P.preimage B i j))))
        (trans (·-cong {A = H} ≋-refl (≋-sym tx) i j) (sym (·-assoc H T B i j))))
      (trans (sym (·-distribʳ-⊞ (L · P.preimage) (H · T) B i j))
        (·-cong {B = B} (≋-trans (≋-sym (split-product M P.preimage T)) e) ≋-refl i j)))

  pull : ∀ {p} (U : Matrix p b) → Through alternative U → Through standard U
  pull U h = hcat K H , proof
    where
    M = proj₁ (Q.realize U h)
    e = proj₂ (Q.realize U h)
    L = colL {p = a} M
    H = colR {p = a} M
    D = H · T
    W = U ⊞ negM D
    residual : W · B ≋ L · A
    residual i j = trans (·-distribʳ-⊞ U (negM D) B i j)
      (trans (+-cong (trans (sym (e i j)) (trans (split-product M A F i j)
        (+-cong refl (trans (·-cong {A = H} ≋-refl (≋-sym tx) i j)
          (sym (·-assoc H T B i j)))))) refl)
      (trans (+-assoc _ _ _) (trans (+-cong refl (neg-cancelˡ D B i j)) (+-identityʳ _))))
    lifted = P.lift W (L , ≋-sym residual)
    K = proj₁ lifted
    k = proj₂ lifted
    proof : hcat K H · standard ≋ U
    proof i j = trans (hcat-product K H P.preimage T i j)
      (trans (+-cong (k i j) refl) (trans (+-assoc _ _ _)
        (trans (+-cong refl (-‿inverseˡ _)) (+-identityʳ _))))

  same-relations : ∀ {p} (U : Matrix p b) → Through standard U ⇔ Through alternative U
  same-relations U = mk⇔ (push U) (pull U)
