{-# OPTIONS --safe --without-K #-}
-- Coefficient laws needed for polynomial tensor certificates.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Coefficients {c ℓ} (R P : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open import Data.Nat.Base as N using (ℕ; zero; suc; _<_; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (_⊔_)
import Matrix.Base S.semiring as M
open import Matrix.Base semiring using (sum)

record Laws : Set (c ⊔ ℓ) where
  field
    coeff : S.Carrier → ℕ → Carrier
    tail : S.Carrier → S.Carrier
    X : S.Carrier
    C : Carrier → S.Carrier
    respect : ∀ {p q} → p S.≈ q → ∀ i → coeff p i ≈ coeff q i
    nil : ∀ i → coeff S.0# i ≈ 0#
    plus : ∀ p q i → coeff (p S.+ q) i ≈ coeff p i + coeff q i
    constant : ∀ a q i → coeff (C a S.* q) i ≈ a * coeff q i
    next : ∀ p i → coeff (tail p) i ≈ coeff p (suc i)
    start : ∀ p q → coeff (p S.* q) 0 ≈ coeff p 0 * coeff q 0
    step : ∀ p q i → coeff (p S.* q) (suc i) ≈
      coeff p 0 * coeff q (suc i) + coeff (tail p S.* q) i
    shift₀ : ∀ q → coeff (X S.* q) 0 ≈ 0#
    shift : ∀ q i → coeff (X S.* q) (suc i) ≈ coeff q i
    unit : coeff S.1# 0 ≈ 1#

module Leading (L : Laws) where
  open Laws L
  Lead : ℕ → S.Carrier → Carrier → Set ℓ
  Lead h p a = (∀ i → i < h → coeff p i ≈ 0#) × (coeff p h ≈ a)

  change : ∀ {h p q a b} → p S.≈ q → a ≈ b → Lead h q a → Lead h p b
  change {h} e d (z , v) = (λ i lt → trans (respect e i) (z i lt)) , trans (respect e h) (trans v d)

  add : ∀ {h p q a b} → Lead h p a → Lead h q b → Lead h (p S.+ q) (a + b)
  add {h} {p} {q} (z , x) (w , y) =
    (λ i lt → trans (plus p q i) (trans (+-cong (z i lt) (w i lt)) (+-identityˡ _))) ,
    trans (plus p q h) (+-cong x y)

  scale : ∀ {h p b} a → Lead h p b → Lead h (C a S.* p) (a * b)
  scale {h} {p} a (z , x) =
    (λ i lt → trans (constant a p i) (trans (*-cong refl (z i lt)) (zeroʳ _))) ,
    trans (constant a p h) (*-cong refl x)

  raise : ∀ {h p a} → Lead h p a → Lead (suc h) (X S.* p) a
  raise {h} {p} (z , x) = (λ { zero _ → shift₀ p ; (suc i) (s≤s lt) → trans (shift p i) (z i lt) }) ,
    trans (shift p h) x

  total : ∀ {h n} (f : Fin n → S.Carrier) (g : Fin n → Carrier) →
    (∀ i → Lead h (f i) (g i)) → Lead h (M.sum f) (sum g)
  total {h} {zero} f g e = (λ i _ → nil i) , nil h
  total {h} {suc n} f g e = add (e zero) (total (λ i → f (suc i)) (λ i → g (suc i)) (λ i → e (suc i)))

  private
    peel : ∀ {h p a} → Lead (suc h) p a → Lead h (tail p) a
    peel {h} {p} (z , x) = (λ i lt → trans (next p i) (z (suc i) (s≤s lt))) , trans (next p h) x

    extend : ∀ {k p q b} → coeff p 0 ≈ 0# → Lead k (tail p S.* q) b → Lead (suc k) (p S.* q) b
    extend {k} {p} {q} z (w , y) =
      (λ { zero _ → trans (start p q) (trans (*-cong z refl) (zeroˡ _))
         ; (suc i) (s≤s lt) → trans (reduce i) (w i lt) }) , trans (reduce k) y
      where
      reduce : ∀ i → coeff (p S.* q) (suc i) ≈ coeff (tail p S.* q) i
      reduce i = trans (step p q i)
        (trans (+-cong (trans (*-cong z refl) (zeroˡ _)) refl) (+-identityˡ _))

    times₀ : ∀ {h p q a b} → Lead h p a → Lead 0 q b → Lead h (p S.* q) (a * b)
    times₀ {zero} {p} {q} x y = (λ i ()) , trans (start p q) (*-cong (proj₂ x) (proj₂ y))
    times₀ {suc h} x y = extend (proj₁ x 0 (s≤s N.z≤n)) (times₀ (peel x) y)

  times : ∀ {h k p q a b} → Lead h p a → Lead k q b → Lead (h N.+ k) (p S.* q) (a * b)
  times {zero} {k} {p} {q} x y = change (S.*-comm p q) (*-comm _ _) (times₀ y x)
  times {suc h} x y = extend (proj₁ x 0 (s≤s N.z≤n)) (times (peel x) y)
