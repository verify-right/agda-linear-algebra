{-# OPTIONS --safe --without-K #-}
-- Distinct Frobenius conjugates (see `LinearAlgebra.FiniteFieldConjugates`).
-- Frobenius conjugates of a root are distinct below the degree.
--
-- Let f be irreducible of degree d = suc ef over F_q, K = F_q[X]/(g) = F_{qⁿ} with n = suc eg, d ∣ n,
-- and α ∈ K a root of f (the image of f under F_q → K), φ = x ↦ x^q.
--   * φ^k is a ring endomorphism of K fixing F_q (`FiniteFieldSubfield.Closure`), so it commutes
--     with evaluation of polynomials over F_q: φ^k (f(α)) = f(φ^k α) (`eval-frob^`). Hence every
--     conjugate φ^k α is a root (`root-frob^`).
--   * If φ^m α = α with m ≥ 1, then φ^m fixes every element Ψ(x) = x(α) of the image of the
--     embedding Ψ : F_q[X]/(f) → K of α (`per-of-fixed`).
--   * The image has q^d elements and lies in the subfield fixed by φ^k for every period k of the
--     image with k ∣ n. The Euclidean algorithm on periods (`LinearAlgebra.PeriodEuclid`), applied
--     to d and m, gives a common period k ∣ d ∣ n, k ≤ m, and q^d ≤ q^k forces d ≤ k
--     (`period-bound`, reusing `FiniteFieldEmbeddingOnlyIf.Only.image-count`).
--   * So φ^i α = φ^j α with i < j < d gives φ^(j−i) α = α (φ is injective) and d ≤ j − i < d,
--     a contradiction (`conjugates-distinct`).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.14
--   (the conjugates α, α^q, …, α^(q^(d−1)) of a root of an irreducible f of degree d are distinct).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; _+_; _^_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_; ∣-trans; ∣⇒≤)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂; _×_)
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.Fin.Base as F
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Properties using (toℕ<n)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldConjugateDistinct {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (ef : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f ef)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : q ≡ p ^ r)
  where

import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import Algebra.Polynomial.Base isFieldF as PF
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open import LinearAlgebra.FiniteFieldSubfield isFieldF inverseF 1≢0F g eg J using (frob^; frob^-pow; module Closure)
open TowerExtension g eg J using (multF)
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import Algebra.Polynomial.Base TG.isField as PK
import LinearAlgebra.EvalEndomorphism as EE

import LinearAlgebra.FiniteFieldEmbedding isFieldF inverseF 1≢0F f ef I g eg J as FE
import LinearAlgebra.FiniteFieldEmbeddingOnlyIf isFieldF inverseF 1≢0F f ef I g eg J as OI
import LinearAlgebra.PeriodEuclid
import LinearAlgebra.FiniteFieldRootInExtension
import LinearAlgebra.FiniteFieldConjugates isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as CJ
open import Data.Nat.Base using (_<_)
module TF = FFT.Tower isFieldF inverseF 1≢0F f ef I
import Algebra.Polynomial.MonogenicField
import Algebra.Polynomial.MonogenicQuotient
import Data.Fin.Properties
module MF = Algebra.Polynomial.MonogenicField isFieldF Data.Fin.Properties._≟_ inverseF
module MQ = Algebra.Polynomial.MonogenicQuotient isFieldF Data.Fin.Properties._≟_ inverseF f {suc ef}

module _ (char-F : multF p 𝟙 ≡ 𝟘) where
  open Closure p r prime card-F char-F
  eval-frob^ = CJ.eval-frob^ char-F
  frob^-plus = CJ.frob^-plus char-F

  -- Conjugates of a fixed root α.
  module ForRoot (α : TG.K) (root : PK.eval (BC.mapP f) α ≡ TG.0K) where
    private
      emb = FE.embedding α root
      module O = OI.Only (proj₁ emb) (proj₂ emb)

    frob^-inj : ∀ a {x y} → frob^ a x ≡ frob^ a y → x ≡ y
    frob^-inj a {x} {y} h = O.cancel a x y (trans (sym (frob^-pow a x)) (trans h (frob^-pow a y)))

    per-aux : ∀ m P → frob^ m α ≡ α → TG.pow (q ^ m) (PK.eval (BC.mapP P) α) ≡ PK.eval (BC.mapP P) α
    per-aux m P h = trans (sym (frob^-pow m _)) (trans (eval-frob^ m P α) (cong (PK.eval (BC.mapP P)) h))

    -- If φ^m α = α, the image of Ψ_α has period m.
    per-of-fixed : ∀ m → frob^ m α ≡ α → O.Per m
    per-of-fixed m h x = per-aux m (MQ.toP (MF.Irreducible.f-degree I) (FE.Eval.dec α root x)) h

    module Eu = LinearAlgebra.PeriodEuclid O.Per O.P-sub

    -- Kept abstract so that the recursion of `euclid` is not unfolded on symbolic input.
    abstract
      euclid-period : ∀ m → O.Per (suc m) → ∃ λ k → O.Per k × (k ∣ suc ef) × (k ∣ suc m)
      euclid-period m Pm = Eu.euclid (suc ef + suc m) (suc ef) (suc m) ℕP.≤-refl (s≤s z≤n) O.Per-d Pm

    module _ (d∣n : suc ef ∣ suc eg) (char-F : multF p 𝟙 ≡ 𝟘) where
      bound-from : ∀ m → (∃ λ k → O.Per k × (k ∣ suc ef) × (k ∣ suc m)) → suc ef ≤ suc m
      bound-from m (k , Pk , kd , km) = ℕP.≤-trans d≤k (∣⇒≤ km)
        where
        hk : q ^ suc ef ≤ q ^ k
        hk = O.image-count p r prime card-F char-F k (∣-trans kd d∣n) Pk
        1<q : 1 < q
        1<q = LinearAlgebra.FiniteFieldRootInExtension.two≤ isFieldF inverseF 1≢0F f ef I g eg J 𝟙 𝟘 1≢0F
        d≤k : suc ef ≤ k
        d≤k = ℕP.≮⇒≥ (λ k<d → ℕP.<⇒≱ (ℕP.^-monoʳ-< q 1<q k<d) hk)

      -- A period m ≥ 1 of the image of Ψ_α is at least d.
      period-bound : ∀ m → O.Per (suc m) → suc ef ≤ suc m
      period-bound m Pm = bound-from m (euclid-period m Pm)

      conjugates-distinct : ∀ i m → i + suc m < suc ef
        → frob^ i α ≡ frob^ (i + suc m) α → ⊥
      conjugates-distinct i m lt h =
        ℕP.<⇒≱ lt (ℕP.≤-trans (period-bound m (per-of-fixed (suc m) fixed))
                                (ℕP.m≤n+m (suc m) i))
        where
        fixed : frob^ (suc m) α ≡ α
        fixed = frob^-inj i (trans (sym (frob^-plus i (suc m) α)) (sym h))

      -- The conjugates α, φα, …, φ^(d−1) α are pairwise distinct.
      conjugates : AllPairs _≢_ (tabulate {n = suc ef} (λ i → frob^ (F.toℕ i) α))
      conjugates = APP.tabulate⁺-< (λ {i} {j} i<j h → lt-split (F.toℕ i) (F.toℕ j) i<j (toℕ<n j) h)
        where
        split : ∀ i j → i < j → ∃ λ m → j ≡ i + suc m
        split zero (suc j) _ = j , refl
        split (suc i) (suc j) (s≤s i<j) with split i j i<j
        ... | m , refl = m , refl
        lt-split : ∀ i j → i < j → j < suc ef → frob^ i α ≡ frob^ j α → ⊥
        lt-split i j i<j j<d h with split i j i<j
        ... | m , refl = conjugates-distinct i m j<d h
