{-# OPTIONS --safe --without-K #-}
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

module LinearAlgebra.FiniteFieldConjugates {q : ℕ}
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

module _ (char-F : multF p 𝟙 ≡ 𝟘) where
  open Closure p r prime card-F char-F

  -- φ^k commutes with evaluation of polynomials over F_q.
  eval-frob^ : ∀ k (P : List (Fin q)) a
    → frob^ k (PK.eval (BC.mapP P) a) ≡ PK.eval (BC.mapP P) (frob^ k a)
  eval-frob^ k = EE.eval-endomorphism TG.isField TG.embed (frob^ k)
    (zero-subfield k) (frob^-+ k) (frob^-* k) (frob^-embed k)

  -- Conjugates of a root are roots.
  root-frob^ : ∀ k α → PK.eval (BC.mapP f) α ≡ TG.0K → PK.eval (BC.mapP f) (frob^ k α) ≡ TG.0K
  root-frob^ k α root = trans (sym (eval-frob^ k f α)) (trans (cong (frob^ k) root) (zero-subfield k))

  frob^-plus : ∀ a b x → frob^ (a + b) x ≡ frob^ a (frob^ b x)
  frob^-plus zero b x = refl
  frob^-plus (suc a) b x = cong TG.frob (frob^-plus a b x)

