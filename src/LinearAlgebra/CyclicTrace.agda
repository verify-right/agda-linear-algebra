{-# OPTIONS --safe --without-K #-}
-- The trace recurrence agrees with the additive twisted trace. A period
-- fixes the sum. Separating the identity from shorter powers is stronger.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.CyclicTrace {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (ring : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (σ : A → A) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b) where

open import Algebra.Bundles using (CommutativeRing)
private
  R : CommutativeRing _ _
  R = record { isCommutativeRing = ring }
open CommutativeRing R hiding (refl; sym; trans; ring)
open import Algebra.Properties.Group (CommutativeRing.+-group R) using (inverseʳ-unique)
import Data.Empty
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to z; suc to s)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import LinearAlgebra.CharacterIndependence ring using (module Family)

Fixed : A → Set
Fixed a = σ a ≡ a

Scalar : Set
Scalar = Σ A Fixed

fixed-+ : ∀ {a b} → Fixed a → Fixed b → Fixed (a + b)
fixed-+ {a} {b} p q = trans (add a b) (cong₂ _+_ p q)

fixed-* : ∀ {a b} → Fixed a → Fixed b → Fixed (a * b)
fixed-* {a} {b} p q = trans (mul a b) (cong₂ _*_ p q)

fixed-neg : ∀ {a} → Fixed a → Fixed (- a)
fixed-neg {a} h = inverseʳ-unique a _ (trans (cong (_+ σ (- a)) (sym h))
  (trans (sym (add a (- a))) (trans (cong σ (-‿inverseʳ a)) σ0)))

fixed-inverse : ∀ {a b} → Fixed a → a * b ≡ 1# → Fixed b
fixed-inverse {a} {b} h eq = trans (sym (*-identityʳ _))
  (trans (cong (σ b *_) (sym eq)) (trans (sym (*-assoc _ a b))
    (trans (cong (_* b) step) (*-identityˡ b))))
  where
  step : σ b * a ≡ 1#
  step = trans (*-comm _ _) (trans (cong (_* σ b) (sym h))
    (trans (sym (mul a b)) (trans (cong σ eq) σ1)))

pow : ℕ → A → A
pow zero x = x
pow (suc n) x = σ (pow n x)

tr : ℕ → A → A
tr zero x = 0#
tr (suc n) x = x + tr n (σ x)

tr-add : ∀ n x y → tr n (x + y) ≡ tr n x + tr n y
tr-add zero x y = sym (+-identityˡ _)
tr-add (suc n) x y = trans (cong ((x + y) +_)
  (trans (cong (tr n) (add x y)) (tr-add n (σ x) (σ y))))
  (interchange x y _ _)
  where
  interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  interchange a b c d = trans (+-assoc a b _) (trans (cong (a +_)
    (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
    (sym (+-assoc a c _)))

tr-scale : ∀ n {a} → Fixed a → ∀ x → tr n (a * x) ≡ a * tr n x
tr-scale zero {a} h x = sym (zeroʳ a)
tr-scale (suc n) {a} h x = trans (cong ((a * x) +_)
  (trans (cong (tr n) (trans (mul a x) (cong (_* σ x) h))) (tr-scale n h (σ x))))
  (sym (distribˡ a x _))

private
  commute : ∀ n x → pow n (σ x) ≡ pow (suc n) x
  commute zero x = refl
  commute (suc n) x = cong σ (commute n x)

  telescope : ∀ n x → x + σ (tr n x) ≡ tr n x + pow n x
  telescope zero x = trans (cong (x +_) σ0) (trans (+-identityʳ _) (sym (+-identityˡ _)))
  telescope (suc n) x = trans (cong (x +_) (trans (add x _) (telescope n (σ x))))
    (trans (sym (+-assoc x _ _)) (cong (x + tr n (σ x) +_) (commute n x)))

  cancel : ∀ x {u v} → x + u ≡ x + v → u ≡ v
  cancel x {u} {v} eq = trans (sym (undo u)) (trans (cong ((- x) +_) eq) (undo v))
    where
    undo : ∀ a → (- x) + (x + a) ≡ a
    undo a = trans (sym (+-assoc _ x a)) (trans (cong (_+ a) (-‿inverseˡ x)) (+-identityˡ _))

trace-fixed : ∀ n x → pow n x ≡ x → Fixed (tr n x)
trace-fixed n x p = cancel x (trans (telescope n x)
  (trans (cong (tr n x +_) p) (+-comm _ x)))

private
  one : ∀ n → pow n 1# ≡ 1#
  one zero = refl
  one (suc n) = trans (cong σ (one n)) σ1

pow-product : ∀ n x y → pow n (x * y) ≡ pow n x * pow n y
pow-product zero x y = refl
pow-product (suc n) x y = trans (cong σ (pow-product n x y)) (mul _ _)

orbit : ∀ {n} → Fin n → A → A
orbit i = pow (toℕ i)

orbit-sum : ∀ n x → sum {n} (λ i → orbit i x) ≡ tr n x
orbit-sum zero x = refl
orbit-sum (suc n) x = cong (x +_) (trans (sum-cong-≋ {n = n}
  (λ i → sym (commute (toℕ i) x))) (orbit-sum n (σ x)))

module Orbit (f : ℕ) where
  module C = Family _*_ 1# (orbit {suc f}) (λ i → one (toℕ i)) (λ i → pow-product (toℕ i))

  Shorter : Set
  Shorter = ∀ i → ∃ λ x → x ≢ pow (suc (toℕ {f} i)) x

  Exact : Set
  Exact = (∀ x → pow (suc f) x ≡ x) × Shorter

  separate : (∀ x → x ≢ 0# → ∃ λ y → x * y ≡ 1#) → Shorter → C.Separates z
  separate inv short = C.field-separation inv z λ where
    z ne → Data.Empty.⊥-elim (ne refl)
    (s i) _ → short i
