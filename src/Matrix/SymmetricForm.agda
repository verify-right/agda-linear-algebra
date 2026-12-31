{-# OPTIONS --safe --without-K #-}
-- Cauchy–Schwarz and reverse Cauchy–Schwarz for symmetric rational bilinear
-- forms B, with Q x = B x x.
--   radical-neg             : Q x = 0, B x y ≠ 0, Q y ≥ 0 give a vector v with Q v < 0
--   psd-radical             : Q ≥ 0 and Q x = 0 imply B x y = 0
--   psd-cauchy-schwarz      : Q ≥ 0 implies (B x y)² ≤ Q x · Q y
--   reverse-cauchy-schwarz  : Q ≤ 0 on ker u and Q x > 0 imply Q x · Q y ≤ (B x y)²
-- Only closure of V under addition and scaling and linearity in the first
-- argument are used; no basis, dimension, eigenvalues or nondegeneracy.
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
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.RationalOrder using (square-nonneg)
open +-*-Solver

private
  2ℚ : ℚ
  2ℚ = 1ℚ + 1ℚ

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

  Q : V → ℚ
  Q x = B x x

  comb : ℚ → V → ℚ → V → V
  comb s x t y = (s ⊙ x) ⊕ (t ⊙ y)

  B-combˡ : ∀ s x t y z → B (comb s x t y) z ≡ s * B x z + t * B y z
  B-combˡ s x t y z = trans (B-⊕ _ _ z) (cong₂ _+_ (B-⊙ s x z) (B-⊙ t y z))

  B-combʳ : ∀ z s x t y → B z (comb s x t y) ≡ s * B z x + t * B z y
  B-combʳ z s x t y = trans (B-sym z _) (trans (B-combˡ s x t y z)
    (cong₂ (λ p q → s * p + t * q) (B-sym x z) (B-sym y z)))

  Q-comb : ∀ s x t y → Q (comb s x t y) ≡ s * s * Q x + 2ℚ * (s * t) * B x y + t * t * Q y
  Q-comb s x t y = trans (B-combˡ s x t y _)
    (trans (cong₂ (λ p q → s * p + t * q) (B-combʳ x s x t y)
             (trans (B-combʳ y s x t y) (cong (λ p → s * p + t * Q y) (B-sym y x))))
      (solve 5 (λ s t p b q → s :* (s :* p :+ t :* b) :+ t :* (s :* b :+ t :* q)
                 := s :* s :* p :+ con 2ℚ :* (s :* t) :* b :+ t :* t :* q) refl s t (Q x) (B x y) (Q y)))

  ----------------------------------------------------------------------
  -- Radical of a form that is nonnegative on the span of x and y.

  radical-test : V → V → V
  radical-test x y = comb (Q y + 1ℚ) x (- B x y) y

  radical-neg : ∀ x y → Q x ≡ 0ℚ → B x y ≢ 0ℚ → 0ℚ ≤ Q y → Q (radical-test x y) < 0ℚ
  radical-neg x y Qx0 ne Qy≥0 with Q (radical-test x y) <? 0ℚ
  ... | yes h = h
  ... | no h = ⊥-elim (ne (square-zero b (cancel-nonpos weight>0 (diff-nonpos⇒≤ (subst (_≤ 0ℚ) (sym (+-identityʳ _)) bound)))))
    where
    b d : ℚ
    b = B x y
    d = Q y
    weight>0 : 0ℚ < d + 2ℚ
    weight>0 = <-≤-trans (positive⁻¹ 2ℚ) (subst (_≤ d + 2ℚ) (+-identityˡ 2ℚ) (+-monoˡ-≤ 2ℚ Qy≥0))
    value : Q (radical-test x y) ≡ - ((d + 2ℚ) * (b * b))
    value = trans (Q-comb (d + 1ℚ) x (- b) y)
      (trans (cong (λ p → (d + 1ℚ) * (d + 1ℚ) * p + 2ℚ * ((d + 1ℚ) * - b) * b + - b * - b * d) Qx0)
        (solve 2 (λ d b → (d :+ con 1ℚ) :* (d :+ con 1ℚ) :* con 0ℚ :+ con 2ℚ :* ((d :+ con 1ℚ) :* :- b) :* b :+ :- b :* :- b :* d
                   := :- ((d :+ con 2ℚ) :* (b :* b))) refl d b))
    bound : (d + 2ℚ) * (b * b) ≤ 0ℚ
    bound = subst (_≤ 0ℚ) (solve 1 (λ p → :- (:- p) := p) refl _)
      (neg-antimono-≤ (subst (0ℚ ≤_) value (≮⇒≥ h)))

  ----------------------------------------------------------------------
  -- Cauchy–Schwarz.

  -- Q x · y − B x y · x, the component of y that is B-orthogonal to x.
  orthogonal : V → V → V
  orthogonal x y = comb (Q x) y (- B x y) x

  B-orthogonal : ∀ x y → B x (orthogonal x y) ≡ 0ℚ
  B-orthogonal x y = trans (B-combʳ x (Q x) y (- B x y) x)
    (solve 2 (λ p b → p :* b :+ :- b :* p := con 0ℚ) refl (Q x) (B x y))

  Q-orthogonal : ∀ x y → Q (orthogonal x y) ≡ Q x * (Q x * Q y - B x y * B x y)
  Q-orthogonal x y = trans (Q-comb (Q x) y (- B x y) x)
    (trans (cong (λ p → Q x * Q x * Q y + 2ℚ * (Q x * - B x y) * p + - B x y * - B x y * Q x) (B-sym y x))
      (solve 3 (λ p q b → p :* p :* q :+ con 2ℚ :* (p :* :- b) :* b :+ :- b :* :- b :* p
                 := p :* (p :* q :- b :* b)) refl (Q x) (Q y) (B x y)))

  module Positive (psd : ∀ v → 0ℚ ≤ Q v) where

    psd-radical : ∀ x y → Q x ≡ 0ℚ → B x y ≡ 0ℚ
    psd-radical x y Qx0 with B x y ≟ 0ℚ
    ... | yes e = e
    ... | no ne = ⊥-elim (<-irrefl refl (<-≤-trans (radical-neg x y Qx0 ne (psd y)) (psd (radical-test x y))))

    psd-cauchy-schwarz : ∀ x y → B x y * B x y ≤ Q x * Q y
    psd-cauchy-schwarz x y with <-cmp 0ℚ (Q x)
    ... | tri< Qx>0 _ _ = diff-nonneg⇒≤ (cancel-nonneg Qx>0 (subst (0ℚ ≤_) (Q-orthogonal x y) (psd (orthogonal x y))))
    ... | tri≈ _ e _ = ≤-reflexive (trans (cong (λ b → b * b) (psd-radical x y (sym e)))
                                      (sym (trans (cong (_* Q y) (sym e)) (*-zeroˡ (Q y)))))
    ... | tri> _ _ Qx<0 = ⊥-elim (<-irrefl refl (<-≤-trans Qx<0 (psd x)))

  ----------------------------------------------------------------------
  -- Reverse Cauchy–Schwarz.

  module Reverse (u : V → ℚ)
    (u-⊕ : ∀ x y → u (x ⊕ y) ≡ u x + u y)
    (u-⊙ : ∀ s x → u (s ⊙ x) ≡ s * u x)
    (on-kernel : ∀ v → u v ≡ 0ℚ → Q v ≤ 0ℚ) where

    reverse-cauchy-schwarz : ∀ x y → 0ℚ < Q x → Q x * Q y ≤ B x y * B x y
    reverse-cauchy-schwarz x y Qx>0 =
      diff-nonpos⇒≤ (cancel-nonpos Qx>0 (subst (_≤ 0ℚ) (Q-orthogonal x y) Qz≤0))
      where
      z w : V
      z = orthogonal x y
      w = comb (u x) z (- u z) x
      ux≢0 : u x ≢ 0ℚ
      ux≢0 e = <-irrefl refl (<-≤-trans Qx>0 (on-kernel x e))
      uw : u w ≡ 0ℚ
      uw = trans (u-⊕ _ _) (trans (cong₂ _+_ (u-⊙ (u x) z) (u-⊙ (- u z) x))
             (solve 2 (λ p q → p :* q :+ :- q :* p := con 0ℚ) refl (u x) (u z)))
      Qw : Q w ≡ u x * u x * Q z + u z * u z * Q x
      Qw = trans (Q-comb (u x) z (- u z) x)
        (trans (cong (λ b → u x * u x * Q z + 2ℚ * (u x * - u z) * b + - u z * - u z * Q x)
                 (trans (B-sym z x) (B-orthogonal x y)))
          (solve 4 (λ p q r s → p :* p :* r :+ con 2ℚ :* (p :* :- q) :* con 0ℚ :+ :- q :* :- q :* s
                     := p :* p :* r :+ q :* q :* s) refl (u x) (u z) (Q z) (Q x)))
      step : u x * u x * Q z ≤ 0ℚ
      step = ≤-trans
        (subst (_≤ u x * u x * Q z + u z * u z * Q x) (+-identityʳ _)
          (+-monoʳ-≤ (u x * u x * Q z) (*-nonneg (square-nonneg (u z)) (<⇒≤ Qx>0))))
        (subst (_≤ 0ℚ) Qw (on-kernel w uw))
      Qz≤0 : Q z ≤ 0ℚ
      Qz≤0 = cancel-nonpos (square-pos ux≢0) step
