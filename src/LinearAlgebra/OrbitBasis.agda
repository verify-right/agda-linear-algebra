{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.OrbitBasis {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) where

-- Columns of the orbit matrix are indexed by field elements.
-- Its reduced rows give coordinates and their pivots give basis elements.
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base as F using (toℕ; inject₁)
open import Data.Fin.Properties using (_≟_; toℕ-inject₁)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Function.Bundles using (module Equivalence)
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.CyclicTrace isField σ σ0 σ1 add mul
open Orbit f
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Kernel; dot; dot-cong)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; _ᵀ)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (RREF; row; pivot-column; unit; at-pivot)
open import LinearAlgebra.ReducedEchelon.Existence isField nontrivial _≟_ inverse using (form; reduce)
open import LinearAlgebra.ReducedEchelon.Transport isField nontrivial _≟_ inverse using (module Action)
open import LinearAlgebra.ReducedEchelon.Finite isField inverse nontrivial using (full-row-rank; height)
import LinearAlgebra.FrobeniusLeg isField inverse nontrivial as Leg

private
  module T = Action σ σ0 σ1 add mul

  same : ∀ n x → Leg.pow σ n x ≡ pow n x
  same zero x = refl
  same (suc n) x = cong σ (same n x)

  X : Matrix (suc f) q
  X = orbit

module Periodic (period : ∀ x → pow (suc f) x ≡ x) where
  private
    cycle : ∀ x → Leg.pow σ (suc f) x ≡ x
    cycle x = trans (same (suc f) x) (period x)
    module L = Leg.Closure σ {f} cycle

    stable : T.Stable X
    stable i = Id (suc f) j , λ x → trans (sym (same (suc (toℕ i)) x))
      (trans (sym (L.pow-next i x))
        (trans (same (toℕ j) x) (sym (dot-row j (λ l → X l x)))))
      where j = Leg.next σ i

    shift : ∀ n x → pow n (σ x) ≡ σ (pow n x)
    shift zero x = refl
    shift (suc n) x = cong σ (shift n x)

    inj : ∀ {x y} → σ x ≡ σ y → x ≡ y
    inj {x} {y} e = trans (sym (period x)) (trans (sym (shift f x))
      (trans (cong (pow f) e) (trans (shift f y) (period y))))

  r : ℕ
  r = proj₁ (form X)

  E : RREF q r
  E = proj₂ (form X)

  b : Row r
  b = pivot-column E

  coordinates : Fin q → Row r
  coordinates x j = row E j x

  fixed : ∀ x j → Fixed (coordinates x j)
  fixed x j = Equivalence.to (T.criterion X) stable j x

  expand : ∀ x → dot b (coordinates x) ≡ x
  expand x = trans step (sym (eq x))
    where
    h = proj₁ (proj₂ (proj₂ (reduce X))) F.zero
    c = proj₁ h
    eq = proj₂ h
    open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
    step : dot b (coordinates x) ≡ dot c (coordinates x)
    step = trans (dot-sym b _) (trans (dot-cong (coordinates x)
      (λ j → trans (eq (b j)) (at-pivot E c j))) (dot-sym _ c))

  module ExactOrder (short : Shorter) where
    private
      apart : ∀ {k} → (∀ i → ∃ λ x → x ≢ pow (suc (toℕ {k} i)) x) →
        ∀ (i j : Fin (suc k)) → i ≢ j → ∃ λ x → orbit i x ≢ orbit j x
      apart h F.zero F.zero ne = ⊥-elim (ne refl)
      apart h F.zero (F.suc j) ne = h j
      apart h (F.suc i) F.zero ne = proj₁ (h i) , λ e → proj₂ (h i) (sym e)
      apart {suc k} h (F.suc i) (F.suc j) ne with apart {k}
        (λ l → proj₁ (h (inject₁ l)) , λ e → proj₂ (h (inject₁ l))
          (trans e (cong (λ n → pow (suc n) (proj₁ (h (inject₁ l)))) (sym (toℕ-inject₁ l)))))
        i j (λ e → ne (cong F.suc e))
      ... | x , neq = x , λ e → neq (inj e)

      trivial : ∀ v → Kernel (X ᵀ) v → ∀ i → v i ≡ 𝟘
      trivial v h i = C.Relation.independent v h i (C.field-separation inverse i (apart short i))

    size : r ≡ suc f
    size = trans (height X) (full-row-rank X trivial)
