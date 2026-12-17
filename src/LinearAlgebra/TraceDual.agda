{-# OPTIONS --safe --without-K #-}
-- Interpolation expresses the identity as a sum of translated traces.
-- Expanding the multipliers in fixed coordinates yields reconstruction.
open import Data.Nat.Base using (ℕ)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.TraceDual {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (ring : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (σ : A → A) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) where
open import Algebra.Bundles using (CommutativeRing)
private
  R : CommutativeRing _ _
  R = record { isCommutativeRing = ring }
open CommutativeRing R hiding (refl; sym; trans; ring; zero)
open import Data.Nat.Base using (suc)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum)
open import LinearAlgebra.CyclicTrace ring σ σ0 σ1 add mul
open Orbit f
open C using (Span; eval; scale; plus; change)

Tr : A → A
Tr = tr (suc f)

private
  module L (x : A) = C.Relation (λ i → orbit i x)

  eval-tr : ∀ a x → L.value x (λ i → orbit i a) ≡ Tr (a * x)
  eval-tr a x = trans (sum-cong-≋ {n = suc f} (λ i → sym (pow-product (toℕ i) a x))) (orbit-sum (suc f) (a * x))

module Pairing (sep : C.Separates zero) where
  radical-zero : ∀ x → (∀ y → Tr (y * x) ≡ 0#) → x ≡ 0#
  radical-zero x h = L.independent x (λ y → trans (eval-tr y x) (h y)) zero sep

  module _ (test : ∀ a → Dec (a ≡ 0#)) where
    private
      find : ∀ x {u} → Span u → L.value x u ≢ 0# → ∃ λ y → Tr (y * x) ≢ 0#
      find x (eval y) ne = y , λ eq → ne (trans (eval-tr y x) eq)
      find x (change eq h) ne = find x h λ e → ne (trans (sym (L.respects x eq)) e)
      find x (scale a {u} h) ne = find x h λ e →
        ne (trans (L.linear x a u) (trans (cong (a *_) e) (zeroʳ _)))
      find x (plus {u} {v} h g) ne with test (L.value x u)
      ... | no nz = find x h nz
      ... | yes eq = find x g λ e → ne (trans (L.additive x u v)
        (trans (cong₂ _+_ eq e) (+-identityˡ _)))

    witness : ∀ x → x ≢ 0# → ∃ λ y → Tr (y * x) ≢ 0#
    witness x ne with C.select zero sep
    ... | u , h , pick = find x h λ e → ne (trans (sym (pick (λ i → orbit i x))) e)

-- Coordinates need not be unique for reconstruction.
record Spanning {m} (b : Fin m → A) : Set where
  field
    coord : A → Fin m → A
    scalar : ∀ a i → Fixed (coord a i)
    expand : ∀ a → sum (λ i → b i * coord a i) ≡ a

module Reconstruction (sep : C.Separates zero) {m} (b : Fin m → A) (B : Spanning b) where
  open Spanning B
  private
    read : (Fin m → A) → A → A
    read c x = sum (λ i → b i * Tr (c i * x))

    leaf : ∀ a y x → read (λ j → coord a j * y) x ≡ a * Tr (y * x)
    leaf a y x = trans (sum-cong-≋ {n = m} step)
      (trans (sym (*-distribʳ-sum (Tr (y * x)) (λ i → b i * coord a i)))
        (cong (_* Tr (y * x)) (expand a)))
      where
      step : ∀ i → b i * Tr ((coord a i * y) * x) ≡ (b i * coord a i) * Tr (y * x)
      step i = trans (cong (b i *_) (trans (cong Tr (*-assoc _ y x))
        (tr-scale (suc f) (scalar a i) (y * x)))) (sym (*-assoc _ _ _))

    combine : ∀ c d x → read (λ j → c j + d j) x ≡ read c x + read d x
    combine c d x = trans (sum-cong-≋ {n = m} (λ i →
      trans (cong (b i *_) (trans (cong Tr (distribʳ x (c i) (d i)))
        (tr-add (suc f) _ _))) (distribˡ (b i) _ _)))
      (∑-distrib-+ (λ i → b i * Tr (c i * x)) (λ i → b i * Tr (d i * x)))

    synthesize : ∀ {u} → Span u → ∀ a → ∃ λ c → ∀ x → read c x ≡ a * L.value x u
    synthesize (eval y) a = (λ j → coord a j * y) , λ x →
      trans (leaf a y x) (cong (a *_) (sym (eval-tr y x)))
    synthesize (change eq h) a with synthesize h a
    ... | c , p = c , λ x → trans (p x) (cong (a *_) (L.respects x eq))
    synthesize (scale t {u} h) a with synthesize h (a * t)
    ... | c , p = c , λ x → trans (p x)
      (trans (*-assoc a t _) (cong (a *_) (sym (L.linear x t u))))
    synthesize (plus {u} {v} h g) a with synthesize h a | synthesize g a
    ... | c , p | d , q = (λ j → c j + d j) , λ x → trans (combine c d x)
      (trans (cong₂ _+_ (p x) (q x)) (trans (sym (distribˡ a _ _))
        (cong (a *_) (sym (L.additive x u v)))))

    result : ∃ λ c → ∀ x → read c x ≡ x
    result with C.select zero sep
    ... | u , h , pick with synthesize h 1#
    ...   | c , p = c , λ x → trans (p x) (trans (*-identityˡ _) (pick (λ i → orbit i x)))

  dual : Fin m → A
  dual = proj₁ result

  reconstruct : ∀ x → sum (λ j → b j * Tr (dual j * x)) ≡ x
  reconstruct = proj₂ result
