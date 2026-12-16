{-# OPTIONS --safe --without-K #-}
-- The field 𝔽₂ on Fin 2 and a worked kernel: the left kernel of a 2×2 matrix of rank 1.
module Freyd.F2 where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using ()
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; isEquivalence; cong₂)
open import Algebra.Structures using (IsCommutativeRing; IsCommutativeMonoid; IsMonoid; IsSemigroup; IsMagma; IsAbelianGroup; IsGroup; IsRing)
open import Data.Empty using (⊥-elim)

F : Set
F = Fin 2
pattern o = zero
pattern i = suc zero

_⊕_ _⊗_ : F → F → F
o ⊕ y = y
i ⊕ o = i
i ⊕ i = o
o ⊗ y = o
i ⊗ y = y

⊖_ : F → F
⊖ x = x

all2 : (P : F → Set) → P o → P i → ∀ x → P x
all2 P po pi o = po
all2 P po pi i = pi

isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ o i
isField = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _⊕_ }
                                 ; assoc = λ x y z → a3 x y z }
          ; identity = (λ x → refl) , (λ x → ⊕-idʳ x) }
        ; inverse = (λ x → ⊕-inv x) , (λ x → ⊕-inv x)
        ; ⁻¹-cong = λ { refl → refl } }
      ; comm = λ x y → c2 x y }
    ; *-cong = cong₂ _⊗_
    ; *-assoc = λ x y z → m3 x y z
    ; *-identity = (λ x → refl) , (λ x → ⊗-idʳ x)
    ; distrib = (λ x y z → d1 x y z) , (λ x y z → d2 x y z) }
  ; *-comm = λ x y → mc x y }
  where
  ⊕-idʳ : ∀ x → x ⊕ o ≡ x
  ⊕-idʳ = all2 _ refl refl
  ⊗-idʳ : ∀ x → x ⊗ i ≡ x
  ⊗-idʳ = all2 _ refl refl
  ⊕-inv : ∀ x → x ⊕ x ≡ o
  ⊕-inv = all2 _ refl refl
  a3 : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
  a3 = all2 _ (all2 _ (all2 _ refl refl) (all2 _ refl refl)) (all2 _ (all2 _ refl refl) (all2 _ refl refl))
  c2 : ∀ x y → x ⊕ y ≡ y ⊕ x
  c2 = all2 _ (all2 _ refl refl) (all2 _ refl refl)
  m3 : ∀ x y z → (x ⊗ y) ⊗ z ≡ x ⊗ (y ⊗ z)
  m3 = all2 _ (all2 _ (all2 _ refl refl) (all2 _ refl refl)) (all2 _ (all2 _ refl refl) (all2 _ refl refl))
  mc : ∀ x y → x ⊗ y ≡ y ⊗ x
  mc = all2 _ (all2 _ refl refl) (all2 _ refl refl)
  d1 : ∀ x y z → x ⊗ (y ⊕ z) ≡ (x ⊗ y) ⊕ (x ⊗ z)
  d1 = all2 _ (all2 _ (all2 _ refl refl) (all2 _ refl refl)) (all2 _ (all2 _ refl refl) (all2 _ refl refl))
  d2 : ∀ x y z → (y ⊕ z) ⊗ x ≡ (y ⊗ x) ⊕ (z ⊗ x)
  d2 = all2 _ (all2 _ (all2 _ refl refl) (all2 _ refl refl)) (all2 _ (all2 _ refl refl) (all2 _ refl refl))

inverse : ∀ x → x ≢ o → ∃ λ y → x ⊗ y ≡ i
inverse o ne = ⊥-elim (ne refl)
inverse i ne = i , refl

nontrivial : _≢_ {A = F} i o
nontrivial ()

-- Worked example: the left kernel of M = [[1,1],[1,1]] over 𝔽₂ is spanned by (1,1).
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Algebra.Bundles using (CommutativeRing)
open import Freyd.Kernel Field using (WeakKernel; kernel)
open import Freyd.Presentation (CommutativeRing.semiring Field) using (Obj; obj; Map; map)
open import Data.Product.Base using (proj₁; proj₂)

M : Fin 2 → Fin 2 → F
M _ _ = i

private
  module WK = WeakKernel fieldWeakKernel

left-kernel-dimension : proj₁ (WK.ker M) ≡ 1
left-kernel-dimension = refl

left-kernel-row : proj₂ (WK.ker M) zero zero ≡ i
left-kernel-row = refl

-- Freyd kernel of the sum map 𝔽₂² → 𝔽₂ (free presentations): one generator (the diagonal), no relations.
private
  A B : Obj
  A = obj 2 0 (λ ())
  B = obj 1 0 (λ ())

  sum-map : Map A B
  sum-map = map (λ _ _ → i) (λ ()) (λ ())

kernel-generators : Obj.gen (kernel fieldWeakKernel sum-map) ≡ 1
kernel-generators = refl

kernel-relations : Obj.rel (kernel fieldWeakKernel sum-map) ≡ 0
kernel-relations = refl
