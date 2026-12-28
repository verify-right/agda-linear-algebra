{-# OPTIONS --safe --without-K #-}
-- The type-valued triangle inequality for relative positions, from a co-prefix certificate.
--
-- For full commensurable lattices L₁, L₂, L₃ in a common space, [BKF] §1.5.4 Lemma 8 asserts
--     d(L₁,L₃)  ≼  d(L₁,L₂) + d(L₂,L₃)
-- as types. Over ℤ the relative position is the list of valuations of the Smith factors of a transition
-- matrix, and the two inputs are already proved:
--   * `Arithmetic.SmithProduct.prefix-mul`: gₖ(A)·gₖ(B) ∣ gₖ(AB), where gₖ is the product of the k
--     smallest Smith factors (the gcd of the k × k minors). In valuations: the sum of the k smallest
--     entries of d(L₁,L₃) is at least the sum for d(L₁,L₂) plus that for d(L₂,L₃).
--   * multiplicativity of the determinant: the total degrees add.
-- This module supplies the arithmetic that turns those two statements into the majorization triangle.
-- Writing coP for the sum of the k smallest entries of a type of length n, coP k γ = deg γ − P (n − k) γ,
-- the co-prefix hypothesis at k is the prefix inequality at n − k (`co⇒prefix`), and the prefix sums
-- beyond the length are the degrees, which add (`triangle`).
-- The bridge from matrices to these lists, and the statement over a general discrete valuation ring,
-- are not formalized here.
module Arithmetic.RelativePositionTriangle where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (m∸n≤m; m≤n⇒m∸n≡0; ≰⇒>; <⇒≤; m∸[m∸n]≡n) renaming (_≤?_ to _≤?ₙ_)
open import Data.Integer.Base using (ℤ; _+_; _-_) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P; T)
open import Arithmetic.Legendre using (P-full)

-- Sum of the k smallest entries of a decreasing type of length n.
coP : ℕ → ℕ → List ℤ → ℤ
coP n k γ = T γ - P (n ∸ k) γ

record Triangle (x y z : List ℤ) : Set where
  field
    n      : ℕ
    lenx   : length x ≡ n
    leny   : length y ≡ n
    lenz   : length z ≡ n
    -- determinants multiply
    degree : T z ≡ T x + T y
    -- the k smallest entries: `Arithmetic.SmithProduct.prefix-mul` in valuations
    co     : ∀ k → coP n k x + coP n k y ≤ᶻ coP n k z

module _ {x y z} (t : Triangle x y z) where
  open Triangle t

  -- Inside the common length, the co-prefix hypothesis is the prefix inequality.
  co⇒prefix : ∀ j → j ≤ₙ n → P j z ≤ᶻ P j x + P j y
  co⇒prefix j j≤n = shifted
    where
    k = n ∸ j
    back : n ∸ k ≡ j
    back = m∸[m∸n]≡n j≤n
    step : (T x - P j x) + (T y - P j y) ≤ᶻ T z - P j z
    step = PE.subst (λ i → (T x - P i x) + (T y - P i y) ≤ᶻ T z - P i z) back (co k)
    combined : (T x + T y) - (P j x + P j y) ≤ᶻ (T x + T y) - P j z
    combined = ZP.≤-trans (ZP.≤-reflexive (merge (T x) (P j x) (T y) (P j y)))
                 (ZP.≤-trans step (ZP.≤-reflexive (PE.cong (_- P j z) degree)))
      where merge : ∀ p q r s → (p + r) - (q + s) ≡ (p - q) + (r - s)
            merge = solve-∀
    shifted : P j z ≤ᶻ P j x + P j y
    shifted = cancelˡ-≤ (T x + T y) _ _
      (ZP.≤-trans (ZP.≤-reflexive (PE.sym (undo (T x + T y) (P j x + P j y) (P j z))))
        (ZP.≤-trans (ZP.+-monoˡ-≤ ((P j x + P j y) + P j z) combined)
                    (ZP.≤-reflexive (undo′ (T x + T y) (P j x + P j y) (P j z)))))
      where
      open import Data.Integer.Base using (-_)
      cancelˡ-≤ : ∀ u v w → u + v ≤ᶻ u + w → v ≤ᶻ w
      cancelˡ-≤ u v w h = ZP.≤-trans (ZP.≤-reflexive (PE.sym (strip u v))) (ZP.≤-trans (ZP.+-monoʳ-≤ (- u) h) (ZP.≤-reflexive (strip u w)))
        where strip : ∀ p q → - p + (p + q) ≡ q
              strip p q = PE.trans (PE.sym (ZP.+-assoc (- p) p q)) (PE.trans (PE.cong (_+ q) (ZP.+-inverseˡ p)) (ZP.+-identityˡ q))
      undo : ∀ c u v → (c - u) + (u + v) ≡ c + v
      undo = solve-∀
      undo′ : ∀ c u v → (c - v) + (u + v) ≡ c + u
      undo′ = solve-∀

  -- Beyond the length both sides are the total degrees, which add.
  triangle : ∀ j → P j z ≤ᶻ P j x + P j y
  triangle j with j ≤?ₙ n
  ... | yes j≤n = co⇒prefix j j≤n
  ... | no j>n = ZP.≤-reflexive (PE.trans (P-full j z (PE.subst (_≤ₙ j) (PE.sym lenz) (<⇒≤ (≰⇒> j>n))))
                   (PE.trans degree (PE.cong₂ _+_ (PE.sym (P-full j x (PE.subst (_≤ₙ j) (PE.sym lenx) (<⇒≤ (≰⇒> j>n)))))
                                                  (PE.sym (P-full j y (PE.subst (_≤ₙ j) (PE.sym leny) (<⇒≤ (≰⇒> j>n))))))))
