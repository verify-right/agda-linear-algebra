{-# OPTIONS --safe --without-K #-}
-- A positive period h classifies scalar outputs if dx and dy agree
-- modulo m exactly when h divides x - y. Then Fin h indexes the image.
module Arithmetic.ScalarImage where

open import Data.Nat.Base using (ℕ; zero; suc; NonZero; _<_)
import Data.Nat.Properties as N
import Data.Nat.Divisibility as D
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣⇒∣ᵤ)
open import Data.Integer.DivMod using (_%ℕ_; _/ℕ_; n%ℕd<d; a≡a%ℕn+[a/ℕn]*n)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<; toℕ-injective)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

rep : ∀ {h} → Fin h → ℤ
rep i = + toℕ i

private
  small : ∀ {h n} → n < h → h D.∣ n → n ≡ 0
  small {n = zero} lt dv = refl
  small {n = suc n} lt dv = ⊥-elim (N.<⇒≱ lt (D.∣⇒≤ dv))

distinct : ∀ {h} (i j : Fin h) → + h ∣ (rep i - rep j) → i ≡ j
distinct {h} i j dv = toℕ-injective (Z.+-injective
  (trans (sym (recover (rep i) (rep j)))
    (cong (_+ rep j) (Z.∣i∣≡0⇒i≡0 {rep i - rep j} (small bound (∣⇒∣ᵤ dv))))))
  where
  recover : ∀ x y → x - y + y ≡ x
  recover = solve-∀

  bound : ∣ rep i - rep j ∣ < h
  bound = N.≤-trans (N.≤-reflexive (cong suc (cong ∣_∣ (Z.m-n≡m⊖n (toℕ i) (toℕ j)))))
    (N.≤-<-trans (Z.∣m⊝n∣≤m⊔n (toℕ i) (toℕ j)) (N.⊔-pres-<m (toℕ<n i) (toℕ<n j)))

module Residues (h : ℕ) .{{nz : NonZero h}} where
  index : ℤ → Fin h
  index x = fromℕ< (n%ℕd<d x h)

  reduce : ∀ x → + h ∣ (x - rep (index x))
  reduce x = divides (x /ℕ h) (trans
    (cong₂ _-_ (a≡a%ℕn+[a/ℕn]*n x h) (cong +_ (toℕ-fromℕ< (n%ℕd<d x h))))
    (cancel (+ (x %ℕ h)) ((x /ℕ h) * + h)))
    where
    open import Relation.Binary.PropositionalEquality using (cong₂)
    cancel : ∀ a b → a + b - a ≡ b
    cancel = solve-∀

Period : ℤ → ℤ → ℕ → Set
Period m d h = ∀ x y → m ∣ (d * x - d * y) ⇔ (+ h ∣ (x - y))

module Image {m d : ℤ} {h : ℕ} .{{nz : NonZero h}} (period : Period m d h) where
  open Residues h public

  covers : ∀ x → m ∣ (d * x - d * rep (index x))
  covers x = Equivalence.from (period x _) (reduce x)

  unique : ∀ (i j : Fin h) → m ∣ (d * rep i - d * rep j) → i ≡ j
  unique i j dv = distinct i j (Equivalence.to (period _ _) dv)

-- Integer cosets of nℤ, with the quotient as a witness.
open import Data.Product.Base using (∃; _,_)
module Residue (n : ℕ) .{{nz : NonZero n}} where
  open Residues n
  cover : ∀ x → ∃ λ (i : Fin n) → ∃ λ z → x ≡ + n * z + rep i
  cover x with reduce x
  ... | divides z e = index x , z , trans (restore x (rep (index x)))
    (cong (_+ rep (index x)) (trans e (Z.*-comm z (+ n))))
    where
    restore : ∀ a b → a ≡ a - b + b
    restore = solve-∀

  unique : ∀ (i j : Fin n) z → rep i ≡ + n * z + rep j → i ≡ j
  unique i j z e = distinct i j (divides z (trans (cong (_- rep j) e)
    (trans (drop (+ n * z) (rep j)) (Z.*-comm (+ n) z))))
    where
    drop : ∀ a b → a + b - b ≡ a
    drop = solve-∀
