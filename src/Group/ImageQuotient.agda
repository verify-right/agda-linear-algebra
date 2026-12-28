{-# OPTIONS --safe --without-K #-}
-- Quotient of an abelian group by the image of a homomorphism.
open import Algebra.Bundles using (Group; AbelianGroup)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
module Group.ImageQuotient {a b α β} (A : Group a α) (B : AbelianGroup b β)
  (h : GroupHomomorphism (Group.rawGroup A) (AbelianGroup.rawGroup B)) where

open import Agda.Primitive using (_⊔_)
open import Data.Product.Base using (∃; _,_)
private
  module A = Group A
  module H = GroupHomomorphism h
  open AbelianGroup B
  open import Algebra.Properties.AbelianGroup B using (⁻¹-∙-comm)
  open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (medial)
  f = H.⟦_⟧

infix 4 _∼_
_∼_ : Carrier → Carrier → Set (a ⊔ β)
x ∼ y = ∃ λ r → x ≈ f r ∙ y

embed : ∀ {x y} → x ≈ y → x ∼ y
embed {y = y} e = A.ε , trans e (sym (trans (∙-congʳ H.ε-homo) (identityˡ y)))

private
  flip : ∀ {x y} → x ∼ y → y ∼ x
  flip {x} {y} (r , e) = (r A.⁻¹) , sym
    (trans (∙-cong (H.⁻¹-homo r) e)
      (trans (sym (assoc _ _ y)) (trans (∙-congʳ (inverseˡ (f r))) (identityˡ y))))

  chain : ∀ {x y z} → x ∼ y → y ∼ z → x ∼ z
  chain {z = z} (r , e) (s , d) = r A.∙ s , trans e
    (trans (∙-congˡ d) (trans (sym (assoc _ _ z)) (∙-congʳ (sym (H.homo r s)))))

  add : ∀ {x y z w} → x ∼ y → z ∼ w → (x ∙ z) ∼ (y ∙ w)
  add {y = y} {w = w} (r , e) (s , d) = r A.∙ s , trans (∙-cong e d)
    (trans (medial (f r) y (f s) w) (∙-congʳ (sym (H.homo r s))))

  neg : ∀ {x y} → x ∼ y → (x ⁻¹) ∼ (y ⁻¹)
  neg {y = y} (r , e) = (r A.⁻¹) , trans (⁻¹-cong e)
    (trans (sym (⁻¹-∙-comm (f r) y)) (∙-congʳ (sym (H.⁻¹-homo r))))

quotient : Group b (a ⊔ β)
quotient = record
  { Carrier = Carrier
  ; _≈_ = _∼_
  ; _∙_ = _∙_
  ; ε = ε
  ; _⁻¹ = _⁻¹
  ; isGroup = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record { refl = embed refl ; sym = flip ; trans = chain }
          ; ∙-cong = add }
        ; assoc = λ x y z → embed (assoc x y z) }
      ; identity = (λ x → embed (identityˡ x)) , (λ x → embed (identityʳ x)) }
    ; inverse = (λ x → embed (inverseˡ x)) , (λ x → embed (inverseʳ x))
    ; ⁻¹-cong = neg }
  }

class-zero : ∀ {x} → x ∼ ε → ∃ λ r → x ≈ f r
class-zero (r , e) = r , trans e (identityʳ (f r))

vanish : ∀ r → f r ∼ ε
vanish r = r , sym (identityʳ (f r))
