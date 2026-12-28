{-# OPTIONS --safe --without-K #-}
-- The saturation split of an integer matrix depends only on its column span.
--
-- If span A = span B and A = J·F is a saturation split with P·J = I, then B = J·(P·B) is one too, with
-- the same basis J (`split-span`). For the fullness of P·B: a multiple d·y equals F·x, and A·x = B·z for
-- some z, so (P·B)·z = P·J·F·x = F·x = d·y.
module Arithmetic.SpanSplit where

open import Data.Fin.Base using (zero)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (InSpan)
open import Matrix.SpanSum ZP.+-*-commutativeRing using (_⊑_; span-column)
open import Arithmetic.Saturation using (Split; split; Saturated; Full)
open import Arithmetic.KernelBasis using (span-saturated)

split-span : ∀ {n k l r} {A : Matrix n k} {B : Matrix n l} → A ⊑ B → B ⊑ A → Split A r → Split B r
split-span {l = l} {r} {A} {B} A⊑B B⊑A s = split J P (P · B) retract factor-B full-B
  where
  open Split s
  factor-B : J · (P · B) ≋ B
  factor-B i j = recover (λ k _ → B k j) (span-saturated A _ (B⊑A _ (span-column B j))) i zero

  -- P·(A·x) = F·x.
  coordinates : ∀ x → P · (A · x) ≋ F · x
  coordinates x = ≋-trans (·-cong {A = P} ≋-refl
      (≋-trans (·-cong {B = x} (≋-sym factor) ≋-refl) (·-assoc J F x)))
    (≋-trans (≋-sym (·-assoc P J (F · x))) (≋-trans (·-cong {B = F · x} retract ≋-refl) (·-identityˡ (F · x))))

  full-B : Full (P · B)
  full-B y = lift (full y)
    where
    lift : Saturated F y → Saturated (P · B) y
    lift (d , x , e) = multiple (A⊑B (A · x) (x , ≋-refl))
      where
      multiple : InSpan B (A · x) → Saturated (P · B) y
      multiple (z , h) = d , z , ≋-trans (·-assoc P B z)
        (≋-trans (·-cong {A = P} ≋-refl h) (≋-trans (coordinates x) e))
