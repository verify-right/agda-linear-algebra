{-# OPTIONS --safe --without-K #-}
-- The determinant of a list of columns changes at most by a sign under permutation of the list.
--
-- For columns c : Fin n → Row m (vectors of integers), `Dl xs` is the determinant function D applied
-- to the columns c x for x ∈ xs, in the order of the list xs. If xs ↭ ys (a permutation of lists), then
--     Dl xs ≡ Dl ys   or   Dl xs ≡ − Dl ys                    (`Dl-perm`).
-- Proof: D is alternating (`Matrix.Determinant.D-alternating`); induct on the permutation, using that an
-- alternating function changes sign under swapping two adjacent letters and that a fixed first
-- letter leaves an alternating function of the remaining letters. The statement avoids sorting words
-- and the sign of a permutation.
-- A repeated letter gives 0 (`Dl-repeat`).
module Arithmetic.MinorPermutation where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; fromList; toList)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.Integer.Base as ℤ using (ℤ)
open import Relation.Nullary using (¬_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; cong; trans)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Determinant ZP.+-*-commutativeRing using (Row; D; D-alternating)
open import Algebra.Alternating ZP.+-*-commutativeRing using (Alternating)

-- x = y or x = −y.
Pm : ℤ → ℤ → Set
Pm x y = (x ≡ y) ⊎ (x ≡ ℤ.- y)

Pm-trans : ∀ {x y z} → Pm x y → Pm y z → Pm x z
Pm-trans (inj₁ refl) q = q
Pm-trans (inj₂ refl) (inj₁ refl) = inj₂ refl
Pm-trans (inj₂ refl) (inj₂ refl) = inj₁ (ZP.neg-involutive _)

Pm-neg : ∀ {x y} → Pm x y → Pm (ℤ.- x) y
Pm-neg {x} (inj₁ refl) = inj₂ refl
Pm-neg {x} (inj₂ refl) = inj₁ (ZP.neg-involutive _)

Pm-sym : ∀ {x y} → Pm x y → Pm y x
Pm-sym (inj₁ refl) = inj₁ refl
Pm-sym (inj₂ refl) = inj₂ (sym (ZP.neg-involutive _))

Pm-nz : ∀ {x y} → Pm x y → ¬ x ≡ ℤ.0ℤ → ¬ y ≡ ℤ.0ℤ
Pm-nz (inj₁ refl) nx = nx
Pm-nz (inj₂ e) nx y0 = nx (E.trans e (cong ℤ.-_ y0))

module _ {n m : ℕ} (c : Fin n → Row m) where

  vecOf : (xs : List (Fin n)) → Vec (Row m) (length xs)
  vecOf xs = map c (fromList xs)

  Dl : List (Fin n) → ℤ
  Dl xs = D (vecOf xs)

  -- Permutation invariance of every alternating family G.
  perm-sign : ∀ {xs ys} → xs ↭ ys → (G : ∀ {d} → Vec (Row m) d → ℤ) → (∀ d → Alternating {d = d} G) →
    Pm (G (vecOf xs)) (G (vecOf ys))
  perm-sign refl G alt = inj₁ refl
  perm-sign (prep x p) G alt = perm-sign p (λ v → G (c x ∷ v)) (λ d → proj₂ (alt (suc d)) (c x))
  perm-sign {x ∷ y ∷ xs} {y ∷ x ∷ ys} (swap .x .y p) G alt =
    Pm-trans (inj₁ (proj₁ (proj₁ (alt (suc (suc (length xs))))) (c x) (c y) (vecOf xs)))
      (Pm-neg (perm-sign p (λ v → G (c y ∷ c x ∷ v)) (λ d → proj₂ (proj₂ (alt (suc (suc d))) (c y)) (c x))))
  perm-sign (trans p q) G alt = Pm-trans (perm-sign p G alt) (perm-sign q G alt)

  Dl-perm : ∀ {xs ys} → xs ↭ ys → Pm (Dl xs) (Dl ys)
  Dl-perm p = perm-sign p D D-alternating

  -- A repeated adjacent letter gives 0.
  Dl-repeat : ∀ x (t : List (Fin n)) → Dl (x ∷ x ∷ t) ≡ ℤ.0ℤ
  Dl-repeat x t = proj₂ (proj₁ (D-alternating (suc (suc (length t))))) (c x) (vecOf t)
