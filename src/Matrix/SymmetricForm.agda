{-# OPTIONS --safe --without-K #-}
-- Cauchy–Schwarz and reverse Cauchy–Schwarz for symmetric rational bilinear
-- forms B, with Q x = B x x.
--   radical-neg             : Q x = 0, B x y ≠ 0, Q y ≥ 0 give a vector v with Q v < 0
--   psd-radical             : Q ≥ 0 and Q x = 0 imply B x y = 0
--   psd-cauchy-schwarz      : Q ≥ 0 implies (B x y)² ≤ Q x · Q y
--   reverse-cauchy-schwarz  : Q ≤ 0 on ker u and Q x > 0 imply Q x · Q y ≤ (B x y)²
-- Only closure of V under addition and scaling and linearity in the first
-- argument are used; no basis, dimension, eigenvalues or nondegeneracy.
-- `Form` is the ℚ instance of `Matrix.OrderedSymmetricForm`.
-- References: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, §5.1 (Cauchy–Schwarz). The reverse inequality is
-- the one satisfied by forms of Lorentzian signature; see P. Brändén,
-- J. Huh, Lorentzian polynomials, https://arxiv.org/abs/1902.03719.
module Matrix.SymmetricForm where

open import Data.Rational.Base
open import Data.Rational.Properties
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst; subst₂)
open import Algebra.RationalOrder using (square-nonneg)
import Matrix.OrderedSymmetricForm as Ordered
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open +-*-Solver

private
  strict : ∀ {p q} → p < q → ¬ q ≤ p
  strict p<q q≤p = <-irrefl refl (<-≤-trans p<q q≤p)

------------------------------------------------------------------------
-- Order facts.

*-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
*-nonneg {a} {b} ha hb = subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a {{nonNegative ha}} hb)

*-nonpos : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
*-nonpos {a} {b} ha hb = subst (a * b ≤_) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a {{nonNegative ha}} hb)

cancel-nonpos : ∀ {a t} → 0ℚ < a → a * t ≤ 0ℚ → t ≤ 0ℚ
cancel-nonpos {a} {t} ha h = *-cancelˡ-≤-pos a {{positive ha}} (subst (a * t ≤_) (sym (*-zeroʳ a)) h)

cancel-nonneg : ∀ {a t} → 0ℚ < a → 0ℚ ≤ a * t → 0ℚ ≤ t
cancel-nonneg {a} {t} ha h = *-cancelˡ-≤-pos a {{positive ha}} (subst (_≤ a * t) (sym (*-zeroʳ a)) h)

square-zero : ∀ x → x * x ≤ 0ℚ → x ≡ 0ℚ
square-zero x h with p*q≡0⇒p≡0∨q≡0 (≤-antisym h (square-nonneg x))
... | inj₁ e = e
... | inj₂ e = e

pos⇒≢0 : ∀ {x} → 0ℚ < x → x ≢ 0ℚ
pos⇒≢0 h e = <-irrefl (sym e) h

square-pos : ∀ {x} → x ≢ 0ℚ → 0ℚ < x * x
square-pos {x} ne with 0ℚ <? x * x
... | yes h = h
... | no h = ⊥-elim (ne (square-zero x (≮⇒≥ h)))

diff-nonneg⇒≤ : ∀ {p q} → 0ℚ ≤ q - p → p ≤ q
diff-nonneg⇒≤ {p} {q} h = subst₂ _≤_ (+-identityˡ p)
  (solve 2 (λ p q → (q :- p) :+ p := q) refl p q) (+-monoˡ-≤ p h)

diff-nonpos⇒≤ : ∀ {p q} → p - q ≤ 0ℚ → p ≤ q
diff-nonpos⇒≤ {p} {q} h = subst₂ _≤_
  (solve 2 (λ p q → (p :- q) :+ q := p) refl p q) (+-identityˡ q) (+-monoˡ-≤ q h)

------------------------------------------------------------------------
-- Forms.

module Form {a} {V : Set a} (_⊕_ : V → V → V) (_⊙_ : ℚ → V → V) (B : V → V → ℚ)
  (B-sym : ∀ x y → B x y ≡ B y x)
  (B-⊕ : ∀ x y z → B (x ⊕ y) z ≡ B x z + B y z)
  (B-⊙ : ∀ s x z → B (s ⊙ x) z ≡ s * B x z) where

  private module F = Ordered.Form.On ℚ-field _⊕_ _⊙_ B B-sym B-⊕ B-⊙
  open F public using (Q; comb; B-combˡ; B-combʳ; Q-comb; radical-test; orthogonal; B-orthogonal; Q-orthogonal)

  radical-neg : ∀ x y → Q x ≡ 0ℚ → B x y ≢ 0ℚ → 0ℚ ≤ Q y → Q (radical-test x y) < 0ℚ
  radical-neg x y Qx0 ne Qy≥0 = ≰⇒> (F.radical-neg x y Qx0 ne Qy≥0)

  module Positive (psd : ∀ v → 0ℚ ≤ Q v) where
    open F.Positive psd public

  module Reverse (u : V → ℚ)
    (u-⊕ : ∀ x y → u (x ⊕ y) ≡ u x + u y)
    (u-⊙ : ∀ s x → u (s ⊙ x) ≡ s * u x)
    (on-kernel : ∀ v → u v ≡ 0ℚ → Q v ≤ 0ℚ) where

    reverse-cauchy-schwarz : ∀ x y → 0ℚ < Q x → Q x * Q y ≤ B x y * B x y
    reverse-cauchy-schwarz x y Qx>0 = R.reverse-cauchy-schwarz x y (strict Qx>0)
      where module R = F.Reverse u u-⊕ u-⊙ on-kernel
