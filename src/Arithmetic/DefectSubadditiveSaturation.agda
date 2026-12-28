{-# OPTIONS --safe --without-K #-}
-- Canonical corrections of the residue and truncated saturation defects.  Composition of diagonal maps adds
-- exponent sequences; the defects are subadditive (`Arithmetic.SaturationDefect`), so
-- `Arithmetic.DefectSubadditive` gives exact laws and the associativity coherence of the corrections.
module Arithmetic.DefectSubadditiveSaturation where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊓_)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.SaturationDefect
open import Arithmetic.DefectSubadditive

Seq : Set
Seq = ℕ → ℕ

_⊕_ : Seq → Seq → Seq
a ⊕ b = λ i → a i + b i

module Residue (n : ℕ) where
  sub : Subadditive _⊕_ (residue-defect n)
  sub a b = residue-subadditive n a b

  assoc-inv : ∀ h g f → residue-defect n (h ⊕ (g ⊕ f)) ≡ residue-defect n ((h ⊕ g) ⊕ f)
  assoc-inv h g f = ssum-cong n (λ i → PE.cong residue (PE.sym (N.+-assoc (h i) (g i) (f i))))

  open import Arithmetic.DefectExactLawCore using (ExactLaw)
  residue-corr-law : ∀ g f → ExactLaw (residue-defect n (g ⊕ f)) (corr _⊕_ (residue-defect n) sub g f) (residue-defect n g) (residue-defect n f)
  residue-corr-law = corr-law _⊕_ (residue-defect n) sub

  residue-corr-assoc : ∀ h g f → corr _⊕_ (residue-defect n) sub h (g ⊕ f) + corr _⊕_ (residue-defect n) sub g f
                     ≡ corr _⊕_ (residue-defect n) sub (h ⊕ g) f + corr _⊕_ (residue-defect n) sub h g
  residue-corr-assoc = corr-assoc _⊕_ (residue-defect n) sub assoc-inv

module Truncated (k n : ℕ) where
  sub : Subadditive _⊕_ (truncated-defect k n)
  sub a b = truncated-subadditive k n a b

  assoc-inv : ∀ h g f → truncated-defect k n (h ⊕ (g ⊕ f)) ≡ truncated-defect k n ((h ⊕ g) ⊕ f)
  assoc-inv h g f = ssum-cong n (λ i → PE.cong (k ⊓_) (PE.sym (N.+-assoc (h i) (g i) (f i))))

  open import Arithmetic.DefectExactLawCore using (ExactLaw)
  truncated-corr-law : ∀ g f → ExactLaw (truncated-defect k n (g ⊕ f)) (corr _⊕_ (truncated-defect k n) sub g f) (truncated-defect k n g) (truncated-defect k n f)
  truncated-corr-law = corr-law _⊕_ (truncated-defect k n) sub

  truncated-corr-assoc : ∀ h g f → corr _⊕_ (truncated-defect k n) sub h (g ⊕ f) + corr _⊕_ (truncated-defect k n) sub g f
                       ≡ corr _⊕_ (truncated-defect k n) sub (h ⊕ g) f + corr _⊕_ (truncated-defect k n) sub h g
  truncated-corr-assoc = corr-assoc _⊕_ (truncated-defect k n) sub assoc-inv
