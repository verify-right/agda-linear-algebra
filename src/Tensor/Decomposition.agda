{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Decomposition {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R
open import Data.Nat.Base as N using (ℕ)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin; splitAt; remQuot)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; remQuot-combine)
open import Data.Product.Base using (_,_; uncurry)
open import Data.Sum.Base using ([_,_]′)
open import Data.Unit.Base using (tt)
open import Level using (_⊔_)
open import Matrix.Kronecker R using (sum-↑; sum-combine)
import Relation.Binary.PropositionalEquality as E

data Pure : Shape → Set c where
  [] : Pure []
  _∷_ : ∀ {d ds} → (Fin d → Carrier) → Pure ds → Pure (d ∷ ds)

value : ∀ {ds} → Pure ds → Tensor ds
value [] tt = 1#
value (u ∷ us) (i , is) = u i * value us is

eval : ∀ {ds r} → (Fin r → Pure ds) → Tensor ds
eval f x = sum (λ j → value (f j) x)

record Exact {ds} (T : Tensor ds) (r : ℕ) : Set (c ⊔ ℓ) where
  constructor exact
  field
    terms : Fin r → Pure ds
    sound : eval terms ≈ᵗ T

append : ∀ {ds r s} → (Fin r → Pure ds) → (Fin s → Pure ds) → Fin (r N.+ s) → Pure ds
append {r = r} f g i = [ f , g ]′ (splitAt r i)

append-law : ∀ {ds r s} (f : Fin r → Pure ds) (g : Fin s → Pure ds) x →
  eval (append f g) x ≈ eval f x + eval g x
append-law {r = r} {s} f g x = trans (sum-↑ r (λ i → value (append f g i) x))
  (+-cong (sum-cong-≋ (λ i → reflexive (E.cong (λ t → value ([ f , g ]′ t) x) (splitAt-↑ˡ r i s))))
          (sum-cong-≋ (λ i → reflexive (E.cong (λ t → value ([ f , g ]′ t) x) (splitAt-↑ʳ r s i)))))

flatten : ∀ {ds r s} → (Fin r → Fin s → Pure ds) → Fin (r N.* s) → Pure ds
flatten {s = s} f i = uncurry f (remQuot s i)

flatten-law : ∀ {ds r s} (f : Fin r → Fin s → Pure ds) x →
  eval (flatten f) x ≈ sum (λ i → eval (f i) x)
flatten-law {r = r} {s} f x = trans (sum-combine r {s} (λ i → value (flatten f i) x))
  (sum-cong-≋ λ i → sum-cong-≋ λ j → reflexive
    (E.cong (λ t → value (uncurry f t) x) (remQuot-combine i j)))

transform : ∀ {ds es} → Maps es ds → Pure ds → Pure es
transform [] [] = []
transform (A ∷ As) (u ∷ us) = (λ j → sum (λ i → A j i * u i)) ∷ transform As us

transform-law : ∀ {ds es} (As : Maps es ds) (u : Pure ds) →
  value (transform As u) ≈ᵗ act As (value u)
transform-law [] [] tt = refl
transform-law (A ∷ As) (u ∷ us) (j , js) =
  trans (*-distribʳ-sum _ (λ i → A j i * u i)) (sum-cong-≋ λ i →
    trans (*-assoc _ _ _) (*-cong refl (trans (*-cong refl (transform-law As us js))
      (sym (act-scale As (u i) (value us) js)))))

act-law : ∀ {ds es r} (As : Maps es ds) (f : Fin r → Pure ds) →
  eval (λ i → transform As (f i)) ≈ᵗ act As (eval f)
act-law As f j = trans (sum-cong-≋ (λ i → transform-law As (f i) j))
  (sym (act-sum As (λ i → value (f i)) j))
