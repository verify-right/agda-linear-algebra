{-# OPTIONS --safe --without-K #-}
-- Fixed vectors of a cocycle F_A annihilate no nonzero functional.
--
-- Setting of `LinearAlgebra.FrobeniusDescentCocycle`: K = 𝔽_q, σ of exact order d = f + 1, A a cocycle
-- with F_A^d = id, F_A(x) = A·σ(x), and trow d w = w + F_A w + … + F_A^{d−1} w the twisted trace
-- (a fixed vector by `descended-fixed`). If a row λ satisfies λ·trow d w = 0 for every vector w, then λ = 0.
-- Proof. For w = x·v the trace is Σₜ σᵗ(x)·F_Aᵗ(v) (`iterateF-scale`), so
--   0 = λ·trow d (x·v) = Σₜ σᵗ(x)·βₜ,   βₜ = λ·F_Aᵗ(v),   for every x ∈ K.
-- The maps σᵗ (t < d) are distinct characters of K^×, so Artin's independence of characters
-- (`LinearAlgebra.CharacterIndependence`) gives βₜ = 0. With t = 0: λ·v = 0 for all v, hence λ = 0.
-- Consequence: the F_A-fixed vectors span Kⁿ in the dual sense; this is the first step of
-- multiplicative Hilbert 90 (Serre, Local Fields, Ch. X §1, Prop. 3; Lang, Algebra, Ch. VI, Thm. 10.1).
-- The invertible matrix of fixed vectors is constructed in `LinearAlgebra.FrobeniusDescentBasis` (`fixed-basis`);
-- reconstruction is `LinearAlgebra.FrobeniusDescentCocycleExact.descent`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescentSpan {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) (n : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base as F using (toℕ; inject₁)
open import Data.Fin.Properties using (_≟_; toℕ-inject₁)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym; trans)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; Matrix; dot; dot-cong; _≐_)
open CommutativeRing Field using (_+_; _*_; 0#; 1#) renaming (Carrier to K)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-sym)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-+ʳ; dot-zeroʳ)
import LinearAlgebra.CyclicTrace isField σ σ0 σ1 add mul as C
open C.Orbit f using (Shorter) renaming (module C to Fam)
open import LinearAlgebra.FrobeniusDescentCocycle isField inverse nontrivial σ σ0 σ1 add mul f n
  using (applyA; applyA-cong; iterateF; iterateF-scale; σpow; trow; dot-scaleʳ)
import LinearAlgebra.TwistedTrace as TT
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)

open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-zero)

module Helpers where
  -- F_A^t after one more step.
  iterateF-shift : ∀ A t w → iterateF A t (applyA A w) ≐ iterateF A (suc t) w
  iterateF-shift A zero w k = refl
  iterateF-shift A (suc t) w = applyA-cong A (iterateF-shift A t w)

  -- λ·(w + F w + … + F^{k−1} w) = Σ_{t<k} λ·F^t w.
  trace-dot : ∀ A k w (l : Row n) → dot l (trow A k w) ≡ sum {k} (λ i → dot l (iterateF A (toℕ i) w))
  trace-dot A zero w l = dot-zeroʳ l _ (λ _ → refl)
  trace-dot A (suc k) w l = trans (dot-+ʳ l w (trow A k (applyA A w)))
    (cong (dot l w +_) (trans (trace-dot A k (applyA A w) l)
      (sum-cong-≋ {k} (λ i → dot-cong l (iterateF-shift A (toℕ i) w)))))

  agree : ∀ A t x → σpow A t x ≡ C.pow t x
  agree A zero x = refl
  agree A (suc t) x = cong σ (agree A t x)

  shift : ∀ m x → C.pow m (σ x) ≡ σ (C.pow m x)
  shift zero x = refl
  shift (suc m) x = cong σ (shift m x)

open Helpers public using (trace-dot; agree; shift)

module _ (cycle : ∀ x → C.pow (suc f) x ≡ x) where
  private
    inj : ∀ {x y} → σ x ≡ σ y → x ≡ y
    inj {x} {y} e = trans (sym (cycle x)) (trans (sym (shift f x))
      (trans (cong (C.pow f) e) (trans (shift f y) (cycle y))))

    apart : ∀ {k} → (∀ i → ∃ λ x → x ≢ C.pow (suc (toℕ {k} i)) x) →
      ∀ (i j : Fin (suc k)) → i ≢ j → ∃ λ x → C.orbit i x ≢ C.orbit j x
    apart h F.zero F.zero ne = ⊥-elim (ne refl)
    apart h F.zero (F.suc j) ne = h j
    apart h (F.suc i) F.zero ne = proj₁ (h i) , λ e → proj₂ (h i) (sym e)
    apart {suc k} h (F.suc i) (F.suc j) ne with apart {k}
      (λ l → proj₁ (h (inject₁ l)) , λ e → proj₂ (h (inject₁ l))
        (trans e (cong (λ n → C.pow (suc n) (proj₁ (h (inject₁ l)))) (sym (toℕ-inject₁ l)))))
      i j (λ e → ne (cong F.suc e))
    ... | x , neq = x , λ e → neq (inj e)

  -- It suffices that λ annihilates the traces of the vectors x·e_j.
  annihilator-trivial : C.Orbit.Shorter f → ∀ (A : Matrix n n) (l : Row n) →
    (∀ j x → dot l (trow A (suc f) (λ i → x * Id n j i)) ≡ 0#) → ∀ j → l j ≡ 0#
  annihilator-trivial short A l ann j = trans (sym (dot-row j l)) (trans (dot-sym (Id n j) l) zero-dot)
    where
    v : Row n
    v = Id n j

    -- β t = l·F^t e_j
    β : Fin (suc f) → K
    β i = dot l (iterateF A (toℕ i) v)

    vanish : ∀ x → sum {suc f} (λ i → C.orbit i x * β i) ≡ 0#
    vanish x = trans (sym (sum-cong-≋ {suc f} (λ i → term x i)))
      (trans (sym (trace-dot A (suc f) (λ i → x * v i) l)) (ann j x))
      where
      term : ∀ x i → dot l (iterateF A (toℕ i) (λ k → x * v k)) ≡ C.orbit i x * β i
      term x i = trans (dot-cong l (iterateF-scale A (toℕ i) x v))
        (trans (dot-scaleʳ A (σpow A (toℕ i) x) l (iterateF A (toℕ i) v)) (cong (_* β i) (agree A (toℕ i) x)))

    zero-dot : dot l v ≡ 0#
    zero-dot = Fam.Relation.independent β vanish F.zero
      (Fam.field-separation inverse F.zero (apart short F.zero))
