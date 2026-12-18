{-# OPTIONS --safe --without-K #-}
-- A field embedding preserves powers. Hence the q-power Frobenius fixes
-- every element of the embedded field with q elements.
open import Data.Nat.Base using (ℕ; zero; suc)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
module LinearAlgebra.FrobeniusEmbedding {q d Q : ℕ}
  (E : Extension q d Q) where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (foldr; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)
open Extension E
import LinearAlgebra.FiniteFieldFrobenius as Frobenius
private
  module F = Frobenius field-F inverse-F nontrivial-F

power-F : ℕ → Fin q → Fin q
power-F n x = foldr _*F_ oneF (replicate n x)

power-K : ℕ → Fin Q → Fin Q
power-K n x = foldr _*K_ oneK (replicate n x)

embed-power : ∀ n x → embed (power-F n x) ≡ power-K n (embed x)
embed-power zero x = embed-one
embed-power (suc n) x = trans (embed-mul x (power-F n x))
  (cong (embed x *K_) (embed-power n x))

embedded-fixed : ∀ x → power-K q (embed x) ≡ embed x
embedded-fixed x = trans (Relation.Binary.PropositionalEquality.sym (embed-power q x))
  (cong embed (F.frobenius x))
