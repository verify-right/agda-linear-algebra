{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Tensor.DegenerationZero {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R
open import Tensor.Finite R using (Tensor)
open import Tensor.Zero R using (IsZero)
open import Tensor.Degeneration R P L using (Approx; approx)
import Tensor.Finite P as F
import Tensor.Zero P as ZP
open Tensor.Coefficients.Laws L
open Tensor.Coefficients.Leading R P L
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; _,_; proj₂)
open import Function.Bundles using (_⇔_; mk⇔)

zero-terms : ∀ {ds} h (T : Tensor ds) → Approx T h 0 ⇔ IsZero T
zero-terms h T = mk⇔
  (λ a i → trans (sym (proj₂ (Approx.sound a i))) (nil h))
  (λ e → approx (λ ()) λ i → (λ j _ → nil j) , trans (nil h) (sym (e i)))

FromZero : ∀ {ds} → Tensor ds → ℕ → Set _
FromZero {ds} T h = ∃ λ (A : F.Maps ds ds) →
  ∀ i → Lead h (F.act A (ZP.Z ds) i) (T i)

polynomial : ∀ {ds} h (T : Tensor ds) → FromZero T h ⇔ IsZero T
polynomial {ds} h T = mk⇔
  (λ { (A , e) i → trans (sym (proj₂ (e i))) (trans (respect (ZP.act-zero A i) h) (nil h)) })
  (λ e → F.idMaps ds , λ i → change (ZP.act-zero (F.idMaps ds) i) (sym (e i))
    ((λ j _ → nil j) , nil h))
