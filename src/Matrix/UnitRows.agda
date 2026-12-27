{-# OPTIONS --safe --without-K #-}
-- The linear functionals on Rⁿ are the extensions of the functions on the n unit
-- rows: for each g there is exactly one linear S with S(eᵢ) = g(i), and
-- S(r) = Σᵢ rᵢ·g(i). So two linear functionals that agree on the unit rows are
-- equal (`linear-ext`).
-- Reference: S. Lang, Algebra, revised 3rd ed., 2002, chapter III, section 4.
open import Algebra.Bundles using (Semiring)
module Matrix.UnitRows {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Algebra.LinearFunctional R using (IsLinear; module IsLinear; combination)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Algebra.Properties.Semiring.Sum R using (sum; sum-cong-≋; *-distribˡ-sum)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Matrix.Base R using (I; delta-left; delta-right)
open import Shape.Extension using (IsExtension; agree; determined)

-- The linear functional with value g i at the unit row i.
extend : ∀ {n} → (Fin n → Carrier) → (Fin n → Carrier) → Carrier
extend g r = sum (λ i → r i * g i)

extend-cong : ∀ {n} (g : Fin n → Carrier) {r s : Fin n → Carrier} → (∀ i → r i ≈ s i) → extend g r ≈ extend g s
extend-cong g e = sum-cong-≋ (λ i → *-congʳ (e i))

module _ {n} where

  extend-linear : ∀ g → IsLinear {I = Fin n} (λ _ → ⊤ {c}) (extend g)
  extend-linear g = record
    { local  = λ e → extend-cong g (λ i → e i _)
    ; +-homo = λ r s → trans (sum-cong-≋ (λ i → distribʳ (g i) (r i) (s i))) (∑-distrib-+ {n} _ _)
    ; scale  = λ x r → trans (sum-cong-≋ (λ i → *-assoc x (r i) (g i))) (sym (*-distribˡ-sum {n} x _)) }

  linear-extension : IsExtension _≈_ (I {n}) extend (IsLinear (λ _ → ⊤ {c}))
  linear-extension = record
    { isEquivalence = isEquivalence
    ; lift-hom = extend-linear
    ; lift-η = λ g i → delta-left i g
    ; unique = λ {S} {g} s e r → trans (IsLinear.local s (λ j _ → sym (delta-right j r)))
        (trans (combination s r I) (sum-cong-≋ (λ i → *-congˡ (e i)))) }

  represent : ∀ {S : (Fin n → Carrier) → Carrier} → IsLinear (λ _ → ⊤ {c}) S → ∀ r → S r ≈ extend (λ i → S (I i)) r
  represent = determined linear-extension

  linear-ext : ∀ {S T : (Fin n → Carrier) → Carrier} → IsLinear (λ _ → ⊤ {c}) S → IsLinear (λ _ → ⊤ {c}) T →
    (∀ i → S (I i) ≈ T (I i)) → ∀ r → S r ≈ T r
  linear-ext = agree linear-extension
