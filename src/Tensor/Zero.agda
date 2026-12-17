{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Zero {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Properties using (all?)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Nullary.Decidable using (map′)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

Z : ∀ ds → Tensor ds
Z ds _ = 0#

IsZero : ∀ {ds} → Tensor ds → Set ℓ
IsZero {ds} T = T ≈ᵗ Z ds

act-zero : ∀ {ds es} (A : Maps es ds) → IsZero (act A (Z ds))
act-zero [] tt = refl
act-zero (_∷_ {d = d} A As) (j , js) = trans (sum-cong-≋ {d} λ i →
  trans (*-cong refl (act-zero As js)) (zeroʳ (A j i))) (sum-zero d)

restriction : ∀ {ds} (T : Tensor ds) → Restricts (Z ds) T ⇔ IsZero T
restriction {ds} T = mk⇔
  (λ { (restricts A e) i → trans (sym (e i)) (act-zero A i) })
  (λ h → restricts (idMaps ds) λ i → trans (act-zero (idMaps ds) i) (sym (h i)))

test : (∀ a → Dec (a ≈ 0#)) → ∀ {ds} (T : Tensor ds) → Dec (IsZero T)
test dec {[]} T = map′ (λ e tt → e) (λ h → h tt) (dec (T tt))
test dec {d ∷ ds} T = map′ (λ h → λ { (i , is) → h i is })
  (λ h i is → h (i , is)) (all? {n = d} λ i → test dec (tail-at T i))

stable : (∀ a → ¬ ¬ (a ≈ 0#) → a ≈ 0#) → ∀ {ds} (T : Tensor ds) → ¬ ¬ IsZero T → IsZero T
stable s T nn i = s (T i) λ ne → nn λ h → ne (h i)

-- One coordinate is enough to recover the scalar problem.
scalar-test : (∀ (T : Tensor (1 ∷ [])) → Dec (IsZero T)) → ∀ a → Dec (a ≈ 0#)
scalar-test dec a = map′ (λ h → h (Data.Fin.Base.zero , tt)) (λ e _ → e) (dec (λ _ → a))
  where import Data.Fin.Base

scalar-stable : (∀ (T : Tensor (1 ∷ [])) → ¬ ¬ IsZero T → IsZero T) →
  ∀ a → ¬ ¬ (a ≈ 0#) → a ≈ 0#
scalar-stable s a nn = s (λ _ → a) (λ ne → nn λ e → ne (λ _ → e)) (Data.Fin.Base.zero , tt)
  where import Data.Fin.Base

module Transport {p} {ds} {T : Tensor ds} {B : Set p} (eq : B ⇔ IsZero T) where
  decide : (∀ a → Dec (a ≈ 0#)) → Dec B
  decide dec = map′ (Equivalence.from eq) (Equivalence.to eq) (test dec T)

  recover : (∀ a → ¬ ¬ (a ≈ 0#) → a ≈ 0#) → ¬ ¬ B → B
  recover s nn = Equivalence.from eq (stable s T (λ ne → nn λ b → ne (Equivalence.to eq b)))
