{-# OPTIONS --safe --without-K #-}
-- A linear functional S on Rⁿ is the product with the row of its values at the
-- unit rows (`represent`), S(r) = Σᵢ rᵢ·S(eᵢ). So two linear functionals that
-- agree on the unit rows are equal (`linear-ext`).
-- Reference: S. Lang, Algebra, revised 3rd ed., 2002, chapter III, section 6.
open import Algebra.Bundles using (Semiring)
module Matrix.UnitRows {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Algebra.LinearFunctional R using (Functional; IsLinear; module IsLinear; combination)
open import Algebra.Properties.Semiring.Sum R using (sum; sum-cong-≋)
open import Data.Fin.Base using (Fin)
open import Matrix.Base R using (I; delta-right)

module _ {n p} {P : Fin n → Set p} {S : Functional (Fin n)} (s : IsLinear P S) where

  represent : ∀ r → S r ≈ sum (λ i → r i * S (I i))
  represent r = trans (IsLinear.local s (λ j _ → sym (delta-right j r))) (combination s r I)

linear-ext : ∀ {n p q} {P : Fin n → Set p} {Q : Fin n → Set q} {S T} → IsLinear P S → IsLinear Q T →
  (∀ i → S (I i) ≈ T (I i)) → ∀ r → S r ≈ T r
linear-ext s t e r = trans (represent s r) (trans (sum-cong-≋ (λ i → *-congˡ (e i))) (sym (represent t r)))
