{-# OPTIONS --safe --without-K #-}
-- The ring B[x]/(g) for a monic g = c₀ + c₁X + … + c_{n−1}X^{n−1} + Xⁿ of degree n ≥ 1 over a commutative ring B.
--
-- The ring itself is `Polynomial.Monogenic` (B[X] with equality modulo g, basis 1, x, …, x^{n−1}). Here:
--   * `ι`, `ι-hom`: the constants B → B[x]/(g) form a ring homomorphism;
--   * `ι-injective`: ι b = ι b′ ⇒ b = b′, because b and b′ are reduced representatives (n ≥ 1);
--   * `eval-x`: evaluating the image of p ∈ B[X] at x = X mod g gives p mod g;
--   * `root`: g(x) = 0 in B[x]/(g);
--   * `root-of-multiple`: p(x) = 0 for every multiple p = q·g.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter V, §1, Proposition 1.4.
-- Related formalization: Mathlib `AdjoinRoot.of`, `AdjoinRoot.eval₂_root`, `AdjoinRoot.of.injective_of_degree_ne_zero`
--   (Mathlib/RingTheory/AdjoinRoot.lean, 35ec9f9683d3b0b7779e3c3cad1eee404e19498b).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; toList; replicate)
module Algebra.MonicQuotientRing {b ℓb} (B : CommutativeRing b ℓb) {k : ℕ}
  (c : Vec (CommutativeRing.Carrier B) (suc k)) where

import Level
open import Data.List.Base as L using (List; []; _∷_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Morphism.Construct.Composition as Comp
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (_∷_)
private
  module B = CommutativeRing B
open import Polynomial.ListRing B as PB using (Poly; _≈ₚ_; _*ₚ_; _+ₚ_; const; X; coeffs; at; polyRing)
import Polynomial.Monogenic B c as Mono
import Polynomial.ModIdeal polyRing (Mono.f) as MI
import Polynomial.Multivariate B as MV
open Mono using (f; _≈ᵖ_) public

-- B[x]/(g).
Ring : CommutativeRing b (b Level.⊔ ℓb)
Ring = Mono.Ring

private
  module Q = CommutativeRing Ring
import Polynomial.ListRing Ring as PQ
import Polynomial.Map B Ring as Map

-- g = monic c.
g : Poly
g = f

ι : B.Carrier → Q.Carrier
ι = const

ι-hom : IsRingHomomorphism B.rawRing Q.rawRing ι
ι-hom = Comp.isRingHomomorphism Q.trans (MV.const-hom B) MI.proj-hom

-- x = X mod g.
x : Q.Carrier
x = X

private
  zeros≈[] : ∀ m → toList (replicate m B.0#) ≈ₚ []
  zeros≈[] zero = PB.≈-refl
  zeros≈[] (suc m) = coeffs λ { zero → B.refl ; (suc i) → at (zeros≈[] m) i }

  -- const a ≈ₚ the reduced representative a, 0, …, 0.
  padded : ∀ a → const a ≈ₚ toList (a ∷ replicate k B.0#)
  padded a = PB.cons-cong B.refl (PB.≈-sym (zeros≈[] k))

ι-injective : ∀ {a a′} → ι a Q.≈ ι a′ → a B.≈ a′
ι-injective {a} {a′} e with Mono.unique (a ∷ replicate k B.0#) (a′ ∷ replicate k B.0#)
  (MI.trans′ (MI.lift (PB.≈-sym (padded a))) (MI.trans′ e (MI.lift (padded a′))))
... | h ∷ _ = h

module Map′ = Map ι ι-hom
open Map′ using (mapP) public

-- p(x) = p mod g, for the image of p in (B[x]/(g))[Y].
eval-x : ∀ p → PQ.eval (mapP p) x Q.≈ p
eval-x [] = Q.refl
eval-x (a ∷ p) = Q.trans {j = ι a Q.+ x Q.* p} (Q.+-congˡ {x = ι a} (Q.*-congˡ {x = x} (eval-x p))) (MI.lift (PB.≈-sym (PB.cons-decompose a p)))

-- g(x) = 0.
root : PQ.eval (mapP g) x Q.≈ Q.0#
root = Q.trans (eval-x g) MI.p≈0

-- q·g vanishes at x.
root-of-multiple : ∀ {p} q → p ≈ₚ q *ₚ g → PQ.eval (mapP p) x Q.≈ Q.0#
root-of-multiple {p} q e = Q.trans (eval-x p) (Q.trans (MI.lift e)
  (Q.trans {j = q Q.* Q.0#} (Q.*-congˡ {x = q} MI.p≈0) (Q.zeroʳ q)))
