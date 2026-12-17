{-# OPTIONS --safe --without-K #-}
-- Artin–Dedekind independence by interpolation on a finite family.
-- Related: Mathlib LinearAlgebra/LinearIndependent/Basic.lean,
-- linearIndependent_monoidHom at 35ec9f9683d3b0b7779e3c3cad1eee404e19498b.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.CharacterIndependence {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (ring : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Algebra.Bundles using (CommutativeRing)
private
  R : CommutativeRing _ _
  R = record { isCommutativeRing = ring }
open CommutativeRing R hiding (refl; sym; trans)
open import Algebra.Properties.Group (CommutativeRing.+-group R) using (x∙y⁻¹≈ε⇒x≈y)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to z; suc to s)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+; sum-replicate-zero)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)

module Family {X : Set} (_∙_ : X → X → X) (e : X) {n : ℕ}
  (χ : Fin n → X → A) (unit : ∀ i → χ i e ≡ 1#)
  (mul : ∀ i a b → χ i (a ∙ b) ≡ χ i a * χ i b) where

  -- A certificate is a finite linear combination of evaluations.
  data Span : (Fin n → A) → Set where
    eval : ∀ x → Span (λ i → χ i x)
    scale : ∀ a {u} → Span u → Span (λ i → a * u i)
    plus : ∀ {u v} → Span u → Span v → Span (λ i → u i + v i)
    change : ∀ {u v} → (∀ i → u i ≡ v i) → Span u → Span v

  private
    shift : ∀ {u} → Span u → ∀ x → Span (λ i → u i * χ i x)
    shift (eval y) x = change (λ i → mul i y x) (eval (y ∙ x))
    shift (scale a {u} h) x = change (λ i → sym (*-assoc a (u i) (χ i x))) (scale a (shift h x))
    shift (plus {u} {v} h g) x = change (λ i → sym (distribʳ (χ i x) (u i) (v i))) (plus (shift h x) (shift g x))
    shift (change eq h) x = change (λ i → cong (_* χ i x) (eq i)) (shift h x)

  Separates : Fin n → Set
  Separates t = ∀ j → t ≢ j → ∃ λ x → ∃ λ a → a * (χ t x - χ j x) ≡ 1#

  private
    -- Multiply by (χᵢ(x) − χⱼ(x))/(χₜ(x) − χⱼ(x)).
    cut : ∀ {u} → Span u → ∀ j x a → Span (λ i → (a * (χ i x - χ j x)) * u i)
    cut {u} h j x a = change step (scale a (plus (shift h x) (scale (- χ j x) h)))
      where
      step : ∀ i → a * (u i * χ i x + (- χ j x) * u i) ≡ (a * (χ i x - χ j x)) * u i
      step i = trans (cong (a *_) (trans (cong (_+ (- χ j x) * u i) (*-comm (u i) (χ i x)))
        (sym (distribʳ (u i) (χ i x) (- χ j x))))) (sym (*-assoc a _ _))

    mask : ∀ t → Separates t → ∀ {k} (js : Fin k → Fin n) →
      ∃ λ u → Span u × u t ≡ 1# × (∀ i → t ≢ js i → u (js i) ≡ 0#)
    mask t sep {zero} js = _ , eval e , unit t , λ ()
    mask t sep {suc k} js with mask t sep (λ i → js (s i)) | t ≟ js z
    ... | u , h , ht , rest | yes eq = u , h , ht , λ where
      z ne → ⊥-elim (ne eq)
      (s i) ne → rest i ne
    ... | u , h , ht , rest | no ne with sep (js z) ne
    ...   | x , a , norm = _ , cut h (js z) x a ,
      trans (cong₂ _*_ norm ht) (*-identityˡ _) , λ where
        z _ → trans (cong (_* u (js z)) (trans (cong (a *_) (-‿inverseʳ (χ (js z) x))) (zeroʳ a))) (zeroˡ _)
        (s i) neq → trans (cong ((a * (χ (js (s i)) x - χ (js z) x)) *_) (rest i neq)) (zeroʳ _)

  isolate : ∀ t → Separates t → ∃ λ u → Span u × u t ≡ 1# × (∀ j → t ≢ j → u j ≡ 0#)
  isolate t sep = mask t sep (λ j → j)

  field-separation : (∀ x → x ≢ 0# → ∃ λ y → x * y ≡ 1#) →
    ∀ t → (∀ j → t ≢ j → ∃ λ x → χ t x ≢ χ j x) → Separates t
  field-separation inv t apart j ne with apart j ne
  ... | x , diff with inv (χ t x - χ j x) (λ q → diff (x∙y⁻¹≈ε⇒x≈y _ _ q))
  ...   | a , eq = x , a , trans (*-comm a _) eq

  private
    single : ∀ {k} (t : Fin k) (v : Fin k → A) → (∀ j → t ≢ j → v j ≡ 0#) → sum v ≡ v t
    single {suc k} z v off = trans (cong (v z +_) (trans
      (sum-cong-≋ {n = k} (λ j → off (s j) (λ ()))) (sum-replicate-zero k))) (+-identityʳ _)
    single (s t) v off = trans (cong₂ _+_ (off z (λ ()))
      (single t (λ j → v (s j)) (λ j ne → off (s j) (λ e → ne (Data.Fin.Properties.suc-injective e)))))
      (+-identityˡ _)

  select : ∀ t → Separates t → ∃ λ u → Span u ×
    (∀ (v : Fin n → A) → sum (λ i → u i * v i) ≡ v t)
  select t sep with isolate t sep
  ... | u , h , ht , off = u , h , λ v →
    trans (single t (λ i → u i * v i) (λ j ne →
      trans (cong (_* v j) (off j ne)) (zeroˡ _)))
      (trans (cong (_* v t) ht) (*-identityˡ _))

  module Relation (b : Fin n → A) where
    value : (Fin n → A) → A
    value u = sum (λ i → u i * b i)

    linear : ∀ a u → value (λ i → a * u i) ≡ a * value u
    linear a u = trans (sum-cong-≋ (λ i → *-assoc a (u i) (b i)))
      (sym (*-distribˡ-sum a (λ i → u i * b i)))

    additive : ∀ u v → value (λ i → u i + v i) ≡ value u + value v
    additive u v = trans (sum-cong-≋ (λ i → distribʳ (b i) (u i) (v i)))
      (∑-distrib-+ (λ i → u i * b i) (λ i → v i * b i))

    respects : ∀ {u v} → (∀ i → u i ≡ v i) → value u ≡ value v
    respects eq = sum-cong-≋ (λ i → cong (_* b i) (eq i))

    module _ (vanish : ∀ x → value (λ i → χ i x) ≡ 0#) where
      private
        extend : ∀ {u} → Span u → value u ≡ 0#
        extend (eval x) = vanish x
        extend (scale a {u} h) = trans (linear a u) (trans (cong (a *_) (extend h)) (zeroʳ a))
        extend (plus {u} {v} h g) = trans (additive u v) (trans (cong₂ _+_ (extend h) (extend g)) (+-identityˡ _))
        extend (change eq h) = trans (sym (respects eq)) (extend h)

      independent : ∀ t → Separates t → b t ≡ 0#
      independent t sep with select t sep
      ... | u , h , pick = trans (sym (pick b)) (extend h)
