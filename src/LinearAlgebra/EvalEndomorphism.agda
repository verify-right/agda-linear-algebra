{-# OPTIONS --safe --without-K #-}
-- A ring endomorphism h of K that fixes the image of the coefficient map e : A → K commutes with
-- evaluation of polynomials with coefficients in A: h (P(a)) = P(h a), where P(a) = Σ e(cᵢ)·aⁱ.
-- Induction on the coefficient list, with eval (c ∷ P) a = e c + a · eval P a (Horner form).
-- Applied to φ^k on F_{qⁿ}, this shows that conjugates of a root of P ∈ F_q[X] are roots of P.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1 (evaluation homomorphism).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)

module LinearAlgebra.EvalEndomorphism {A K : Set}
  {_+_ _*_ : K → K → K} {⊖_ : K → K} {0# 1# : K}
  (isRing : IsCommutativeRing _≡_ _+_ _*_ ⊖_ 0# 1#)
  (e : A → K) (h : K → K)
  (h-0 : h 0# ≡ 0#)
  (h-+ : ∀ x y → h (x + y) ≡ h x + h y)
  (h-* : ∀ x y → h (x * y) ≡ h x * h y)
  (h-e : ∀ c → h (e c) ≡ e c)
  where

import Algebra.Polynomial.Base isRing as P

eval-endomorphism : ∀ (p : List A) a → h (P.eval (map e p) a) ≡ P.eval (map e p) (h a)
eval-endomorphism [] a = h-0
eval-endomorphism (c ∷ p) a =
  trans (h-+ (e c) (a * P.eval (map e p) a))
    (cong₂ _+_ (h-e c) (trans (h-* a (P.eval (map e p) a)) (cong (h a *_) (eval-endomorphism p a))))
