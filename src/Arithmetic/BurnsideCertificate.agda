{-# OPTIONS --safe --without-K #-}
-- A spanning certificate for irreducibility (Burnside-type).
--
-- Burnside's theorem: a representation ρ of a group G on a finite-dimensional vector space V over an algebraically
-- closed field is irreducible iff the linear span of the operators ρ(g) is all of End V. Over ℚ the span condition
-- below (for V, and for V^⊗k when absolute irreducibility of the tensor powers is needed) is a *sufficient*
-- certificate that can be checked on finitely many group elements.
--
-- This module does not prove Burnside's theorem and does not decide the span condition. It proves the easy
-- direction in a form that the hypotheses make explicit:
--   * `Reach ρ v w`: w lies in the span of the orbit {ρ(g) v} (an inductive span with `add` and `scale`);
--   * `Certificate`: Reach ρ v w for every nonzero v and every w (the orbit of any nonzero vector spans V);
--   * a subspace predicate that is ρ-invariant and contains a nonzero vector contains everything
--     (`invariant-nonzero⇒full`);
--   * `certificate⇒irreducible`: with the dictionary between `Sub` and subspace predicates stated below, the
--     `irr` argument of `Arithmetic.IrreducibleSemistable.max≡top` follows.
-- The dictionary (`mem`, `closed`, `nonbot⇒nonzero`, `full⇒top`) is a set of explicit hypotheses about the lattice
-- model, not proved here.
--
-- Reference: W. Burnside, Proc. London Math. Soc. 3 (1905); see also T. Y. Lam, "A First Course in Noncommutative
-- Rings", 2nd ed., Theorem 27.4 (Burnside's theorem, in the form of the Density Theorem).
-- Source of the application: Chen–Yuan, arXiv:2611.28474v2.
module Arithmetic.BurnsideCertificate where

open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

module _ {G V S : Set} (ρ : G → V → V) (_+ᵥ_ : V → V → V) (_·_ : S → V → V) where

  data Reach (v : V) : V → Set where
    orbit : ∀ g → Reach v (ρ g v)
    add : ∀ {a b} → Reach v a → Reach v b → Reach v (a +ᵥ b)
    scale : ∀ c {a} → Reach v a → Reach v (c · a)

  -- A predicate P on V is a subspace if it is closed under addition and scaling (zero is not needed here).
  record Closed (P : V → Set) : Set where
    field
      +-closed : ∀ {a b} → P a → P b → P (a +ᵥ b)
      ·-closed : ∀ c {a} → P a → P (c · a)

  Invariant : (V → Set) → Set
  Invariant P = ∀ g {v} → P v → P (ρ g v)

  -- The orbit of every nonzero vector spans V.
  Certificate : (V → Set) → Set
  Certificate NonZero = ∀ v w → NonZero v → Reach v w

  reach⇒mem : ∀ {P v w} → Closed P → Invariant P → P v → Reach v w → P w
  reach⇒mem cl inv pv (orbit g) = inv g pv
  reach⇒mem cl inv pv (add x y) = Closed.+-closed cl (reach⇒mem cl inv pv x) (reach⇒mem cl inv pv y)
  reach⇒mem cl inv pv (scale c x) = Closed.·-closed cl c (reach⇒mem cl inv pv x)

  -- An invariant subspace containing a nonzero vector is everything.
  invariant-nonzero⇒full : ∀ {NonZero P} → Certificate NonZero → Closed P → Invariant P →
    ∀ {v} → NonZero v → P v → ∀ w → P w
  invariant-nonzero⇒full cert cl inv nz pv w = reach⇒mem cl inv pv (cert _ w nz)

  -- Dictionary (explicit hypotheses): elements F of Sub are subspaces `mem F`, and G acts on Sub compatibly with ρ.
  module _ {Sub : Set} (bot top : Sub) (NonZero : V → Set) (act : G → Sub → Sub) (mem : Sub → V → Set)
           (closed : ∀ F → Closed (mem F))
           (inv-mem : ∀ F → (∀ g → act g F ≡ F) → Invariant (mem F))
           (nonbot : ∀ F → F ≡ bot ⊎ Σ V (λ v → NonZero v × mem F v))
           (full⇒top : ∀ F → (∀ w → mem F w) → F ≡ top)
           where

    certificate⇒irreducible : Certificate NonZero → ∀ F → (∀ g → act g F ≡ F) → F ≡ bot ⊎ F ≡ top
    certificate⇒irreducible cert F fixed with nonbot F
    ... | inj₁ e = inj₁ e
    ... | inj₂ (v , nz , pv) =
      inj₂ (full⇒top F (invariant-nonzero⇒full cert (closed F) (inv-mem F fixed) nz pv))
