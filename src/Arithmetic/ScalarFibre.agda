{-# OPTIONS --safe --without-K #-}
-- If output equality has period h and the modulus is rh,
-- the fibre through x has representatives x + ih for 0 ≤ i < r.
module Arithmetic.ScalarFibre where

open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_)
open import Data.Integer.Divisibility.Signed using (_∣_; divides; *-monoˡ-∣; *-cancelʳ-∣)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _,_)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; trans; sym; cong)
open import Arithmetic.ScalarImage using (Period; rep; distinct; module Residues)

record Fibre (q d x : ℤ) (r : ℕ) : Set where
  constructor fibre
  field
    input : Fin r → ℤ
    sound : ∀ i → q ∣ (d * input i - d * x)
    covers : ∀ y → q ∣ (d * y - d * x) → ∃ λ i → q ∣ (y - input i)
    unique : ∀ i j → q ∣ (input i - input j) → i ≡ j

enumerate : ∀ {q d h r} .{{_ : NonZero h}} .{{_ : NonZero r}} →
  q ≡ + r * + h → Period q d h → ∀ x → Fibre q d x r
enumerate {d = d} {h} {r} refl period x = fibre f sound covers unique
  where
  open Residues r
  f : Fin r → ℤ
  f i = x + rep i * + h

  drop : ∀ a b → a + b - a ≡ b
  drop = solve-∀

  sound : ∀ i → + r * + h ∣ (d * f i - d * x)
  sound i = Equivalence.from (period (f i) x) (divides (rep i) (drop x _))

  diff : ∀ a b c t → (a + b * t) - (a + c * t) ≡ (b - c) * t
  diff = solve-∀

  covers : ∀ y → + r * + h ∣ (d * y - d * x) → ∃ λ i → + r * + h ∣ (y - f i)
  covers y p with Equivalence.to (period y x) p
  ... | divides b e = index b , subst (+ r * + h ∣_)
    (trans (sym (diff x b (rep (index b)) (+ h)))
      (cong (_- f (index b)) (trans (cong (λ z → x + z) (sym e)) (restore x y))))
    (*-monoˡ-∣ (+ h) (reduce b))
    where
    restore : ∀ a b → a + (b - a) ≡ b
    restore = solve-∀

  unique : ∀ i j → + r * + h ∣ (f i - f j) → i ≡ j
  unique i j dv = distinct i j (*-cancelʳ-∣ (+ h)
    (subst (+ r * + h ∣_) (diff x (rep i) (rep j) (+ h)) dv))
