{-# OPTIONS --safe --without-K #-}
-- The `FiniteSum` of a set R in bijection with Fin q: Σ F = Σ_{i < q} F (from i).
--
-- The bijection `to`/`from` is a duplicate-free complete enumeration of R (`from` lists R without repetition,
-- and every element occurs). Interchange is `∑-comm`, invariance under a bijection e of R is
-- `sum-permute` for the permutation `to ∘ e ∘ from` of Fin q, and the integer factor comes out by
-- distributivity of ℤ over its finite sums.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (permutation; _⟨$⟩ʳ_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong)
open import Algebra.VectorSum using (FiniteSum)
import Algebra.Properties.CommutativeMonoid.Sum ℤP.+-0-commutativeMonoid as CS
import Algebra.Properties.Semiring.Sum ℤP.+-*-semiring as SS
import Algebra.Properties.Monoid.Sum ℤP.+-0-monoid as MS

module Algebra.VectorSumFin {R : Set} {q : ℕ} (to : R → Fin q) (from : Fin q → R)
  (from-to : ∀ x → from (to x) ≡ x) (to-from : ∀ i → to (from i) ≡ i) where

finiteSum : FiniteSum R
finiteSum = record
  { Σ = λ F → MS.sum (F ∘ from)
  ; Σ-cong = λ e → MS.sum-cong-≗ (λ i → e (from i))
  ; Σ-swap = λ F → CS.∑-comm (λ i j → F (from i) (from j))
  ; Σ-bij = bij
  ; Σ-scale = λ k F → sym (SS.*-distribˡ-sum k (F ∘ from))
  }
  where
  bij : ∀ (e e′ : R → R) → (∀ x → e′ (e x) ≡ x) → (∀ x → e (e′ x) ≡ x) →
    ∀ (F : R → ℤ) → MS.sum (λ i → F (e (from i))) ≡ MS.sum (λ i → F (from i))
  bij e e′ l r F = sym (trans (CS.sum-permute (F ∘ from) π) (MS.sum-cong-≗ (λ i → cong F
    (to-from-e i))))
    where
    π = permutation (to ∘ e ∘ from) (to ∘ e′ ∘ from)
      (λ i → trans (cong to (trans (cong e (from-to _)) (r _))) (to-from i))
      (λ i → trans (cong to (trans (cong e′ (from-to _)) (l _))) (to-from i))
    to-from-e : ∀ i → from (π ⟨$⟩ʳ i) ≡ e (from i)
    to-from-e i = from-to _
