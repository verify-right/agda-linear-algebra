{-# OPTIONS --safe --without-K #-}
-- Roots and affine plane-curve points over a finite field, counted by
-- closed points.
--
-- Let K be a field on Fin Q and frob : K → K a bijection of the form
-- x ↦ x^k (for K = F_{qⁿ} from `LinearAlgebra.FiniteFieldTower.Tower`,
-- frob = x ↦ x^q and frob⁻¹ = x ↦ x^(q^(n−1))).
--   * `Roots g`: if g(frob x) = frob(g x) (true for a polynomial with
--     coefficients fixed by frob, since x ↦ x^q is additive in
--     characteristic p), the roots of g in K are frob-stable, and the number
--     `count r` of roots fixed by frob^r is Σ_{d∣r} d · B_d, where B_d is the
--     number of frob-orbits of roots of size d.
--   * `Curve F`: the same for the points (x, y) ∈ K², encoded as
--     Fin (Q · Q) by `combine`, with F(x, y) = 0 and
--     F(frob x, frob y) = frob(F(x, y)).
-- Both are instances of `NumberTheory.ExtensionPoints.Stable`; frob z = 0
-- forces z = 0 because K has no zero divisors (`pow-zero`).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 1.46 ((a + b)^q = a^q + b^q) and Theorem 3.25;
--   W. M. Schmidt, Equations over Finite Fields, 2nd ed., 2004, Chapter II.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import LinearAlgebra.FiniteFieldTowerPowers using (module Powers)
module LinearAlgebra.FiniteFieldTowerPoints {Q : ℕ}
  {_⊕_ _⊗_ : Fin Q → Fin Q → Fin Q} {⊖_ : Fin Q → Fin Q} {𝟘 𝟙 : Fin Q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (k : ℕ) (frob⁻¹ : Fin Q → Fin Q)
  (frob-frob⁻¹ : ∀ x → Powers.pow isField k (frob⁻¹ x) ≡ x)
  (frob⁻¹-frob : ∀ x → frob⁻¹ (Powers.pow isField k x) ≡ x)
  where

open import Data.Nat.Base using (zero; suc; _*_; _≤_)
import Data.Fin.Base as F
open import Data.Fin.Base using (combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-remQuot)
open import Data.Bool.Base using (Bool)
open import Data.Product.Base using (_,_; proj₁; proj₂; uncurry)
open import Data.List.Base using (foldr; replicate)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.FieldIntegral isField inverse using (integral)
open Powers isField using (pow)
import NumberTheory.ExtensionPoints as EP

frob : Fin Q → Fin Q
frob = pow k

pow-zero : ∀ j z → pow j z ≡ 𝟘 → z ≡ 𝟘
pow-zero zero    z e = Data.Empty.⊥-elim (1≢0 e) where import Data.Empty
pow-zero (suc j) z e with z ≟ 𝟘
... | yes z≡0 = z≡0
... | no  z≢0 = Data.Empty.⊥-elim (integral z≢0 (λ e′ → z≢0 (pow-zero j z e′)) e) where import Data.Empty

-- [z = 0] is unchanged by frob.
isZero : Fin Q → Bool
isZero z = does (z ≟ 𝟘)

isZero-frob : ∀ z → isZero (frob z) ≡ isZero z
isZero-frob z with frob z ≟ 𝟘 | z ≟ 𝟘
... | yes _ | yes _ = refl
... | yes e | no ne = Data.Empty.⊥-elim (ne (pow-zero k z e)) where import Data.Empty
... | no ne | yes refl = Data.Empty.⊥-elim (ne (frob-zero k refl))
  where
  import Data.Empty
  open IsCommutativeRing isField using (zeroˡ)
  frob-zero : ∀ j → j ≡ k → pow j 𝟘 ≡ 𝟘
  frob-zero zero    e = Data.Empty.⊥-elim (1≢0 (trans (sym (frob⁻¹-frob 𝟙)) (trans (cong frob⁻¹ (one k e)) (frob⁻¹-frob 𝟘))))
    where
    import Data.Empty
    one : ∀ j → zero ≡ j → pow j 𝟙 ≡ pow j 𝟘
    one zero refl = refl
  frob-zero (suc j) e = zeroˡ _
... | no _  | no _ = refl

private
  frob⁻¹-isZero : ∀ z → isZero (frob⁻¹ z) ≡ isZero z
  frob⁻¹-isZero z = trans (sym (isZero-frob (frob⁻¹ z))) (cong isZero (frob-frob⁻¹ z))

------------------------------------------------------------------------
-- Roots of a frob-equivariant function g : K → K.

module Roots (g : Fin Q → Fin Q) (equivariant : ∀ x → g (frob x) ≡ frob (g x)) where

  root? : Fin Q → Bool
  root? x = isZero (g x)

  open EP.Stable frob frob⁻¹ frob-frob⁻¹ frob⁻¹-frob root?
    (λ x → trans (cong isZero (equivariant x)) (isZero-frob (g x))) public

------------------------------------------------------------------------
-- Points of the affine plane curve F(x, y) = 0.

module Curve (Fc : Fin Q → Fin Q → Fin Q)
  (equivariant : ∀ x y → Fc (frob x) (frob y) ≡ frob (Fc x y)) where

  -- K² as Fin (Q · Q); coordinates and the action of frob.
  point : ∀ {A : Set} → Fin (Q * Q) → (Fin Q → Fin Q → A) → A
  point i h = uncurry h (remQuot Q i)

  frob² frob⁻² : Fin (Q * Q) → Fin (Q * Q)
  frob² i = point i λ x y → combine (frob x) (frob y)
  frob⁻² i = point i λ x y → combine (frob⁻¹ x) (frob⁻¹ y)

  private
    pair-law : ∀ (u v : Fin Q → Fin Q) → (∀ x → u (v x) ≡ x) → ∀ i →
      point (point i λ x y → combine (v x) (v y)) (λ x y → combine (u x) (u y)) ≡ i
    pair-law u v uv i = trans (cong (uncurry λ x y → combine (u x) (u y)) (remQuot-combine {Q} {Q} _ _))
      (trans (cong₂ combine (uv _) (uv _)) (combine-remQuot {Q} Q i))

  on-curve : Fin (Q * Q) → Bool
  on-curve i = point i λ x y → isZero (Fc x y)

  on-curve-frob : ∀ i → on-curve (frob² i) ≡ on-curve i
  on-curve-frob i = trans (cong (uncurry λ x y → isZero (Fc x y)) (remQuot-combine {Q} {Q} _ _))
    (trans (cong isZero (equivariant _ _)) (isZero-frob _))

  open EP.Stable frob² frob⁻² (pair-law frob frob⁻¹ frob-frob⁻¹) (pair-law frob⁻¹ frob frob⁻¹-frob)
    on-curve on-curve-frob public
