{-# OPTIONS --safe --without-K #-}
-- |Subfield d| = q^d in F_{qⁿ} = F_q[X]/(f) for d ∣ n: the fixed field of
-- φ^d (`LinearAlgebra.FiniteFieldSubfield`) listed without repetition, by
-- `LinearAlgebra.FiniteFieldSubfieldSize.Size.subfield-size`.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 2.6.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Data.Nat.Primality using (Prime)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import LinearAlgebra.FiniteFieldTower as FFT
module LinearAlgebra.FiniteFieldSubfieldSizeTower {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (e : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f e)
  where

open import Data.Nat.Base using (zero; suc; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.List.Base using (length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open FFT isFieldF inverseF 1≢0F using (module Tower)
open Tower f e I
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open TowerExtension f e I using (extension; multF; module Frobenius)
open import LinearAlgebra.FiniteFieldSubfield isFieldF inverseF 1≢0F f e I using (frob^; Subfield)
import LinearAlgebra.FiniteFieldSubfieldSize
open import LinearAlgebra.FrobeniusEmbedding extension using (power-K)

private
  frob≡power : ∀ k x → pow k x ≡ power-K k x
  frob≡power zero x = refl
  frob≡power (suc k) x = cong (x *K_) (frob≡power k x)

module _ (p k : ℕ) (prime : Prime p) (card-F : q ≡ p ^ k)
  (char-F : multF p 𝟙 ≡ 𝟘) (d : ℕ) (d∣n : d ∣ n) where

  open Frobenius p k prime card-F char-F using (characteristic)
  open import LinearAlgebra.FrobeniusAdditive extension characteristic using (Φ; Φⁿ)
  private
    module S = LinearAlgebra.FiniteFieldSubfieldSize.Size extension characteristic d d∣n

    frob^≡Φⁿ : ∀ r x → frob^ r x ≡ Φⁿ r x
    frob^≡Φⁿ zero x = refl
    frob^≡Φⁿ (suc r) x = trans (frob≡power q (frob^ r x)) (cong Φ (frob^≡Φⁿ r x))

  -- A duplicate-free list of all elements of Subfield d, of length q^d.
  subfield-card : Σ (List K) λ xs → AllPairs _≢_ xs × All (Subfield d) xs
    × (∀ x → Subfield d x → x ∈ xs) × length xs ≡ q ^ d
  subfield-card = S.elements , S.elements-distinct
    , All.map (λ {x} fx → trans (frob^≡Φⁿ d x) fx) S.elements-fixed
    , (λ x sx → S.elements-complete x (trans (sym (frob^≡Φⁿ d x)) sx))
    , S.subfield-size
