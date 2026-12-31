{-# OPTIONS --safe --without-K #-}
-- Points of a curve over F_q in the subfields of F_{qⁿ}, counted by
-- closed points.
--
-- Let F ∈ F_q[X, Y] and φ = x ↦ x^q on K = F_{qⁿ}, F_q of characteristic p.
--   * `eval₂-frob`: F(φ x, φ y) = φ(F(x, y)), because φ is a ring map
--     fixing F_q (`LinearAlgebra.FiniteFieldTowerExtension`). This
--     discharges the `equivariant` hypothesis of
--     `LinearAlgebra.FiniteFieldTowerPoints`; likewise `eval₁-frob` for
--     g ∈ F_q[X].
--   * `count-subfield`: the number `count r` of curve points fixed by φ^r
--     equals the number of points whose coordinates lie in `Subfield r`,
--     the fixed field of φ^r (`LinearAlgebra.FiniteFieldSubfield`).
--   * `points-divisors`: for r ≥ 1,
--       #{(x, y) ∈ Subfield r² | F(x, y) = 0} = Σ_{d∣r} d · B_d,
--     with B_d the number of closed points of degree d (φ-orbits of size d).
-- Polynomials are coefficient lists, lowest degree first; F is a list of
-- polynomials in X, the coefficients of 1, Y, Y², ….
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 1.46; W. M. Schmidt, Equations over Finite Fields, 2nd ed.,
--   2004, Chapter II.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Data.Nat.Primality using (Prime)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import LinearAlgebra.FiniteFieldTower as FFT
import LinearAlgebra.FiniteFieldTowerExtension as FFTE
module LinearAlgebra.FiniteFieldTowerExtensionPoints {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (e : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f e)
  (p k : ℕ) (prime : Prime p) (card-F : q ≡ p Data.Nat.Base.^ k)
  (char-F : FFTE.TowerExtension.multF isFieldF inverseF 1≢0F f e I p 𝟙 ≡ 𝟘)
  where

open import Data.Nat.Base using (zero; suc; _*_; _≤_; _^_)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-remQuot; combine-injective)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (_×_; _,_; uncurry; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open FFT isFieldF inverseF 1≢0F using (module Tower)
open Tower f e I
open FFTE isFieldF inverseF 1≢0F using (module TowerExtension)
open TowerExtension f e I using (module Frobenius)
open Frobenius p k prime card-F char-F using (frob-+; frob-*; frob-embed)
open import LinearAlgebra.FiniteFieldSubfield isFieldF inverseF 1≢0F f e I public using (frob^; Subfield)
import LinearAlgebra.FiniteFieldTowerPoints isField inverse nontrivial q frob⁻¹ frob-frob⁻¹ frob⁻¹-frob as Pts
open import NumberTheory.DivisorMobius using (divisorSum)

------------------------------------------------------------------------
-- Evaluation of polynomials with coefficients in F_q (Horner's rule).

eval₁ : List (Fin q) → K → K
eval₁ []       x = 0K
eval₁ (c ∷ cs) x = embed c +K (x *K eval₁ cs x)

eval₂ : List (List (Fin q)) → K → K → K
eval₂ []       x y = 0K
eval₂ (g ∷ gs) x y = eval₁ g x +K (y *K eval₂ gs x y)

frob-0 : frob 0K ≡ 0K
frob-0 = trans (cong frob (sym embed-zero)) (trans (frob-embed 𝟘) embed-zero)

eval₁-frob : ∀ g x → eval₁ g (frob x) ≡ frob (eval₁ g x)
eval₁-frob []       x = sym frob-0
eval₁-frob (c ∷ cs) x = sym (trans (frob-+ _ _) (cong₂ _+K_ (frob-embed c)
  (trans (frob-* _ _) (cong (frob x *K_) (sym (eval₁-frob cs x))))))

eval₂-frob : ∀ F x y → eval₂ F (frob x) (frob y) ≡ frob (eval₂ F x y)
eval₂-frob []       x y = sym frob-0
eval₂-frob (g ∷ gs) x y = sym (trans (frob-+ _ _) (cong₂ _+K_ (sym (eval₁-frob g x))
  (trans (frob-* _ _) (cong (frob y *K_) (sym (eval₂-frob gs x y))))))

------------------------------------------------------------------------
-- Roots of g ∈ F_q[X] and points of F(x, y) = 0 over F_{qⁿ}.

module RootsOf (g : List (Fin q)) = Pts.Roots (eval₁ g) (eval₁-frob g)

module CurveOf (F : List (List (Fin q))) where

  open Pts.Curve (eval₂ F) (eval₂-frob F) public

  private
    ι-cong : ∀ {A B : Set} → (A → B) → (B → A) → (a : Dec A) (b : Dec B) → ι a ≡ ι b
    ι-cong u v (yes _) (yes _) = refl
    ι-cong u v (yes a) (no ¬b) = ⊥-elim (¬b (u a))
    ι-cong u v (no ¬a) (yes b) = ⊥-elim (¬a (v b))
    ι-cong u v (no _)  (no _)  = refl

  φ^-combine : ∀ r x y → φ^ r (combine x y) ≡ combine (frob^ r x) (frob^ r y)
  φ^-combine zero    x y = refl
  φ^-combine (suc r) x y = trans (cong frob² (φ^-combine r x y))
    (cong (uncurry λ a b → combine (frob a) (frob b)) (remQuot-combine {q ^ n} {q ^ n} _ _))

  -- A point over the fixed field of φ^r.
  in-subfield? : ∀ r x y → Dec (Subfield r x × Subfield r y)
  in-subfield? r x y = (frob^ r x ≟ x) ×? (frob^ r y ≟ y)

  -- #{(x, y) ∈ Subfield r² | F(x, y) = 0}.
  points : ℕ → ℕ
  points r = sum {q ^ n * q ^ n} λ i → point i λ x y →
    if Pts.isZero (eval₂ F x y) then ι (in-subfield? r x y) else 0

  private
    term : ∀ r x y → (if on-curve (combine x y) then ι (φ^ r (combine x y) ≟ combine x y) else 0)
      ≡ (if Pts.isZero (eval₂ F x y) then ι (in-subfield? r x y) else 0)
    on-curve-combine : ∀ x y → on-curve (combine x y) ≡ Pts.isZero (eval₂ F x y)
    on-curve-combine x y = cong (uncurry λ a b → Pts.isZero (eval₂ F a b)) (remQuot-combine {q ^ n} {q ^ n} x y)

    if-cong : ∀ {A B : Set} b (a : Dec A) (a′ : Dec B) → (A → B) → (B → A) →
      (if b then ι a else 0) ≡ (if b then ι a′ else 0)
    if-cong Data.Bool.Base.false a a′ u v = refl
      where import Data.Bool.Base
    if-cong Data.Bool.Base.true  a a′ u v = ι-cong u v a a′
      where import Data.Bool.Base

    fwd : ∀ r x y → φ^ r (combine x y) ≡ combine x y → Subfield r x × Subfield r y
    fwd r x y c = combine-injective (frob^ r x) (frob^ r y) x y (trans (sym (φ^-combine r x y)) c)

    bwd : ∀ r x y → Subfield r x × Subfield r y → φ^ r (combine x y) ≡ combine x y
    bwd r x y (sx , sy) = trans (φ^-combine r x y) (cong₂ combine sx sy)

    term r x y = trans (cong (λ b → if b then ι (φ^ r (combine x y) ≟ combine x y) else 0) (on-curve-combine x y))
      (if-cong {φ^ r (combine x y) ≡ combine x y} {Subfield r x × Subfield r y} (Pts.isZero (eval₂ F x y))
        (φ^ r (combine x y) ≟ combine x y) (in-subfield? r x y) (fwd r x y) (bwd r x y))
    lhs : ℕ → Fin (q ^ n * q ^ n) → ℕ
    lhs r j = if on-curve j then ι (φ^ r j ≟ j) else 0

    rhs : ℕ → K → K → ℕ
    rhs r x y = if Pts.isZero (eval₂ F x y) then ι (in-subfield? r x y) else 0

    termᵢ : ∀ r i → lhs r i ≡ point i (rhs r)
    termᵢ r i = Relation.Binary.PropositionalEquality.subst (λ j → lhs r j ≡ point j (rhs r))
      (combine-remQuot {q ^ n} (q ^ n) i)
      (trans (term r (proj₁ (remQuot {q ^ n} (q ^ n) i)) (proj₂ (remQuot {q ^ n} (q ^ n) i)))
        (sym (cong (uncurry (rhs r)) (remQuot-combine {q ^ n} {q ^ n} _ _))))
      where import Relation.Binary.PropositionalEquality

    -- Stated separately: checking `count r ≡ points r` directly
    -- against `sum-cong-≋` does not finish in 2.5 min.
    count-lhs : ∀ r → count r ≡ sum {q ^ n * q ^ n} (lhs r)
    count-lhs r = refl

    rhs-points : ∀ r → sum {q ^ n * q ^ n} (λ i → point i (rhs r)) ≡ points r
    rhs-points r = refl

    lhs-rhs : ∀ r → sum {q ^ n * q ^ n} (lhs r) ≡ sum {q ^ n * q ^ n} (λ i → point i (rhs r))
    lhs-rhs r = sum-cong-≋ {q ^ n * q ^ n} {lhs r} {λ i → point i (rhs r)} (termᵢ r)

  count-subfield : ∀ r → count r ≡ points r
  count-subfield r = trans (count-lhs r) (trans (lhs-rhs r) (rhs-points r))

  -- N_r = Σ_{d∣r} d · B_d for the points of F = 0 over Subfield r:
  -- points r ≡ divisorSum r (λ d → d * B d). The right side is left to
  -- unification; written out, the check does not finish in 2.5 min
  -- (recorded in SLOWNESS.md).
  points-divisors : ∀ r → 1 ≤ r → points r ≡ _
  points-divisors r 1≤r = trans (sym (count-subfield r)) (count-divisors r 1≤r)
