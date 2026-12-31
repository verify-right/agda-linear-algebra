{-# OPTIONS --safe --without-K #-}
-- Powers x^k = x·…·x (as `foldr _·_ 1 (replicate k x)`, the form used by
-- `LinearAlgebra.FiniteFieldFrobenius`) in a commutative ring with
-- propositional equality: (x^a)^b = x^(a·b) (`pow-pow`, from stdlib
-- `Algebra.Properties.Semiring.Exp.^-assocʳ`) and multiplicative maps
-- commute with powers (`pow-hom`).
module LinearAlgebra.FiniteFieldTowerPowers where

open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _*_)
open import Data.List.Base using (foldr; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module Powers {A : Set} {_+_ _·_ : A → A → A} { -_ : A → A} {0# 1# : A}
  (R : IsCommutativeRing _≡_ _+_ _·_ -_ 0# 1#) where
  private
    CR : CommutativeRing _ _
    CR = record { isCommutativeRing = R }
  open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring CR)
    using (^-assocʳ) renaming (_^_ to _^R_)

  pow : ℕ → A → A
  pow k x = foldr _·_ 1# (replicate k x)

  pow≡^ : ∀ k x → pow k x ≡ x ^R k
  pow≡^ zero x = refl
  pow≡^ (suc k) x = cong (x ·_) (pow≡^ k x)

  -- (x^a)^b = x^(a·b).
  pow-pow : ∀ a b x → pow b (pow a x) ≡ pow (a * b) x
  pow-pow a b x = trans (pow≡^ b (pow a x)) (trans (cong (_^R b) (pow≡^ a x))
    (trans (^-assocʳ x a b) (sym (pow≡^ (a * b) x))))

  -- Multiplicative maps preserving 1 commute with powers.
  pow-hom : ∀ {B : Set} {_∙_ : B → B → B} {ε : B} (h : B → A) →
    h ε ≡ 1# → (∀ x y → h (x ∙ y) ≡ h x · h y) →
    ∀ k x → h (foldr _∙_ ε (replicate k x)) ≡ pow k (h x)
  pow-hom h h1 h· zero x = h1
  pow-hom {_∙_ = _∙_} h h1 h· (suc k) x = trans (h· x _) (cong (h x ·_) (pow-hom {_∙_ = _∙_} h h1 h· k x))

