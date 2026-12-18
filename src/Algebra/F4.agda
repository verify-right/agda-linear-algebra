{-# OPTIONS --safe --without-K #-}
-- The field 𝔽₄ = 𝔽₂(ω) with ω² = ω + 1, on Fin 4 by a + bω ↦ a + 2b.
-- The field laws are decided by exhaustive evaluation (`law1`–`law3`), so
-- the only hand-written input is the addition and multiplication tables.
-- Used by `LinearAlgebra.ArtinSchreierF4` and `Semilinear.CocycleF4`.
module Algebra.F4 where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong₂; isEquivalence)
open import Algebra.Structures using (IsCommutativeRing)

K : Set
K = Fin 4

pattern k0 = zero
pattern k1 = suc zero
pattern kω = suc (suc zero)
pattern kω+1 = suc (suc (suc zero))

infixl 6 _+₄_
infixl 7 _*₄_
_+₄_ _*₄_ : K → K → K
k0 +₄ y = y
k1 +₄ k0 = k1
k1 +₄ k1 = k0
k1 +₄ kω = kω+1
k1 +₄ kω+1 = kω
kω +₄ k0 = kω
kω +₄ k1 = kω+1
kω +₄ kω = k0
kω +₄ kω+1 = k1
kω+1 +₄ k0 = kω+1
kω+1 +₄ k1 = kω
kω+1 +₄ kω = k1
kω+1 +₄ kω+1 = k0

k0 *₄ y = k0
k1 *₄ y = y
kω *₄ k0 = k0
kω *₄ k1 = kω
kω *₄ kω = kω+1
kω *₄ kω+1 = k1
kω+1 *₄ k0 = k0
kω+1 *₄ k1 = kω+1
kω+1 *₄ kω = k1
kω+1 *₄ kω+1 = kω

-₄_ : K → K
-₄ x = x

-- Decide an identity of one, two or three variables by evaluating it
-- everywhere; the witness is found by `all?` at type-checking time.
law1 : (f g : K → K) → {True (all? λ x → f x ≟ g x)} → ∀ x → f x ≡ g x
law1 f g {w} = toWitness w
law2 : (f g : K → K → K) → {True (all? λ x → all? λ y → f x y ≟ g x y)} → ∀ x y → f x y ≡ g x y
law2 f g {w} = toWitness w
law3 : (f g : K → K → K → K) → {True (all? λ x → all? λ y → all? λ z → f x y z ≟ g x y z)}
  → ∀ x y z → f x y z ≡ g x y z
law3 f g {w} = toWitness w

isField₄ : IsCommutativeRing _≡_ _+₄_ _*₄_ -₄_ k0 k1
isField₄ = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _+₄_ }
                                 ; assoc = law3 (λ x y z → (x +₄ y) +₄ z) (λ x y z → x +₄ (y +₄ z)) }
          ; identity = (λ x → refl) , law1 (λ x → x +₄ k0) (λ x → x) }
        ; inverse = law1 (λ x → x +₄ x) (λ _ → k0) , law1 (λ x → x +₄ x) (λ _ → k0)
        ; ⁻¹-cong = λ { refl → refl } }
      ; comm = law2 _+₄_ (λ x y → y +₄ x) }
    ; *-cong = cong₂ _*₄_
    ; *-assoc = law3 (λ x y z → (x *₄ y) *₄ z) (λ x y z → x *₄ (y *₄ z))
    ; *-identity = (λ x → refl) , law1 (λ x → x *₄ k1) (λ x → x)
    ; distrib = law3 (λ x y z → x *₄ (y +₄ z)) (λ x y z → x *₄ y +₄ x *₄ z)
              , law3 (λ x y z → (y +₄ z) *₄ x) (λ x y z → y *₄ x +₄ z *₄ x) }
  ; *-comm = law2 _*₄_ (λ x y → y *₄ x) }

inverse₄ : ∀ x → x ≢ k0 → ∃ λ y → x *₄ y ≡ k1
inverse₄ k0 ne = ⊥-elim (ne refl)
inverse₄ k1 _ = k1 , refl
inverse₄ kω _ = kω+1 , refl
inverse₄ kω+1 _ = kω , refl


all4 : (P : K → Set) → P k0 → P k1 → P kω → P kω+1 → ∀ x → P x
all4 P p0 p1 pω pω1 k0 = p0
all4 P p0 p1 pω pω1 k1 = p1
all4 P p0 p1 pω pω1 kω = pω
all4 P p0 p1 pω pω1 kω+1 = pω1
