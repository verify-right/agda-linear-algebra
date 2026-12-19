{-# OPTIONS --safe --without-K #-}
-- The uniformizer X of F[X], with size ν = 1 + degree (0 at 0): the X-adic
-- valuation, i.e. the order of vanishing at 0, of a nonzero polynomial.
-- Instance of `Algebra.UniformizerValuation`.
--   * X ∣ p  ⟺  the constant coefficient of p is 0;
--   * the constant coefficient of a product is the product of constant
--     coefficients, so X is prime over a field;
--   * p = X·y shifts the coefficient list, so ν y < ν p.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.UniformizerValuationPolynomial {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_
  using (Degree; degree-at; View; view; zero-poly; degree; shift; degree-nonzero; _≈?_; module Domain)
open import Algebra.PolynomialEuclidean isField _≟_ inverse 1≢0 using (ν; ν-degree; ν-respects)
import LinearAlgebra.FieldIntegral
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Data.Nat.Properties as ℕP
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.UniformizerValuation polyRing

private
  module F = CommutativeRing Ring
  open Domain (LinearAlgebra.FieldIntegral.integral isField inverse) using (zero-product)

-- X·y = 0 ∷ y.
X-shift : ∀ y → X *ₚ y ≈ₚ (0# ∷ y)
X-shift y = coeffs go
  where
  go : ∀ n → coeff (X *ₚ y) n ≡ coeff (0# ∷ y) n
  go zero = P.trans (coeff-*-cons 0# (1# ∷ []) y 0)
    (P.trans (P.cong₂ _+_ (F.zeroˡ _) refl) (F.+-identityˡ 0#))
  go (suc m) = P.trans (coeff-*-cons 0# (1# ∷ []) y (suc m))
    (P.trans (P.cong₂ _+_ (F.zeroˡ _) refl) (P.trans (F.+-identityˡ _) (inner m)))
    where
    inner : ∀ m → coeff ((1# ∷ []) *ₚ y) m ≡ coeff y m
    inner m = P.trans (coeff-*-cons 1# [] y m)
      (P.trans (P.cong₂ _+_ (F.*-identityˡ _) (zs m)) (F.+-identityʳ _))
      where
      zs : ∀ m → coeff (0# ∷ ([] *ₚ y)) m ≡ 0#
      zs zero = refl
      zs (suc _) = refl

-- X ∣ p ⟺ hd p = 0.
dvd⇒hd : ∀ {p} → Dvd X p → hd p ≡ 0#
dvd⇒hd (y , e) = P.trans (at e 0) (at (X-shift y) 0)

hd⇒dvd : ∀ {p} → hd p ≡ 0# → Dvd X p
hd⇒dvd {p} h = tl p , ≈-trans (split p) (≈-trans (coeffs eq) (≈-sym (X-shift (tl p))))
  where
  eq : ∀ n → coeff (hd p ∷ tl p) n ≡ coeff (0# ∷ tl p) n
  eq zero = h
  eq (suc n) = refl

hd-* : ∀ a b → hd (a *ₚ b) ≡ hd a ⊗ hd b
hd-* [] b = P.sym (F.zeroˡ (hd b))
hd-* (a ∷ p) b = P.trans (coeff-*-cons a p b 0) (F.+-identityʳ _)

X≢0 : ¬ (X ≈ₚ [])
X≢0 e = 1≢0 (at e 1)

prime-X : ∀ {a b} → Dvd X (a *ₚ b) → Dvd X a ⊎ Dvd X b
prime-X {a} {b} d with LinearAlgebra.FieldIntegral.integral isField inverse {hd a} {hd b}
  | dvd⇒hd d
... | ι | h0 with hd a ≟ 𝟘 | hd b ≟ 𝟘
... | yes ha | _ = inj₁ (hd⇒dvd ha)
... | no _ | yes hb = inj₂ (hd⇒dvd hb)
... | no na | no nb = ⊥-elim (ι na nb (P.trans (P.sym (hd-* a b)) h0))

-- p = X·y, p ≠ 0 ⇒ ν y < ν p.
shrink-X : ∀ {p y} → ¬ (p ≈ₚ []) → p ≈ₚ X *ₚ y → ν y < ν p
shrink-X {p} {y} p≢0 e = go (view y)
  where
  go : View y → ν y < ν p
  go (zero-poly z) = ⊥-elim (p≢0 (≈-trans e (≈-trans (*-cong {X} {X} {y} {[]} ≈-refl z) (*-zeroʳ X))))
  go (degree d D _) = P.subst₂ _<_ (P.sym ν-y) (P.sym ν-p) lt
    where
    ν-y : ν y P.≡ suc d
    ν-y = ν-degree D
    lt : suc d < suc (suc d)
    lt = ℕP.n<1+n (suc d)
    ν-p : ν p P.≡ suc (suc d)
    ν-p = P.trans (ν-respects (≈-trans e (X-shift y))) (ν-degree (shift D))

-- Euclid-type divisibility test: X ∣ p is decided by the constant coefficient.
div?-X : ∀ p → Dec (Dvd X p)
div?-X p with hd p ≟ 𝟘
... | yes h = yes (hd⇒dvd h)
... | no h = no (λ d → h (dvd⇒hd d))

-- F[X] at the uniformizer X.
X-uniformizer : Uniformizer
X-uniformizer = record
  { π = X
  ; π≢0 = X≢0
  ; nonunit = λ d → 1≢0 (dvd⇒hd d)
  ; integral = λ {a} {b} → zero-product a b
  ; prime = prime-X
  ; div? = div?-X
  ; ν = ν
  ; shrink = shrink-X
  }
