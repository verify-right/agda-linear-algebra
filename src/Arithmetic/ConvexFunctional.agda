{-# OPTIONS --safe --without-K #-}
-- Convex piecewise-linear functionals of a type, and the truncated-sum form of majorization.
--
-- The truncated sum trunc t γ = Σᵢ min(γᵢ, t) satisfies trunc t γ + excess t γ = T γ (`trunc-excess`),
-- so at equal totals majorization is equivalently stated with truncated sums reversed
-- (`trunc-criterion`: excess t a ≤ excess t b  ⇔  trunc t b ≤ trunc t a).
-- A convex piecewise-linear functional is a nonnegative combination of the hinges x ↦ max(x − t, 0)
-- together with a multiple of the total degree. Writing the hinge part as a list of weight–threshold
-- pairs, `hinge-mono` says such a functional is monotone under majorization, and `functional-mono`
-- adds the affine term (which is constant at equal totals). Reference: Cornut–Peche Irissarry §1.5.1;
-- Marshall–Olkin–Arnold, Inequalities, Prop. 4.B.2 (majorization via the hinge family).
module Arithmetic.ConvexFunctional where

open import Data.List.Base using (List; []; _∷_; map)
open import Data.Integer.Base using (ℤ; _+_; _-_; _*_; _⊓_; _⊔_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (T)
open import Arithmetic.Legendre using (excess)

trunc : ℤ → List ℤ → ℤ
trunc t [] = 0ℤ
trunc t (x ∷ xs) = (x ⊓ t) + trunc t xs

-- min(x, t) + max(x − t, 0) = x, entry by entry.
private
  entry : ∀ x t → (x ⊓ t) + ((x - t) ⊔ 0ℤ) ≡ x
  entry x t with x ZP.≤? t
  ... | yes x≤t = PE.trans (PE.cong₂ _+_ (ZP.i≤j⇒i⊓j≡i x≤t) (ZP.i≤j⇒i⊔j≡j (ZP.i≤j⇒i-j≤0 x≤t))) (ZP.+-identityʳ x)
  ... | no t<x = PE.trans (PE.cong₂ _+_ (ZP.i≥j⇒i⊓j≡j (ZP.<⇒≤ (ZP.≰⇒> t<x))) (ZP.i≥j⇒i⊔j≡i (ZP.i≤j⇒0≤j-i (ZP.<⇒≤ (ZP.≰⇒> t<x)))))
              (r x t)
    where r : ∀ u v → v + (u - v) ≡ u
          r = solve-∀

trunc-excess : ∀ t xs → trunc t xs + excess t xs ≡ T xs
trunc-excess t [] = PE.refl
trunc-excess t (x ∷ xs) =
  PE.trans (regroup (x ⊓ t) (trunc t xs) ((x - t) ⊔ 0ℤ) (excess t xs))
           (PE.cong₂ _+_ (entry x t) (trunc-excess t xs))
  where regroup : ∀ p q r s → p + q + (r + s) ≡ p + r + (q + s)
        regroup = solve-∀

-- Cancellation of a common summand in an inequality.
private
  cancelʳ-≤ : ∀ u v w → u + w ≤ᶻ v + w → u ≤ᶻ v
  cancelʳ-≤ u v w h = ZP.≤-trans (ZP.≤-reflexive (PE.sym (undo u))) (ZP.≤-trans (ZP.+-monoˡ-≤ (- w) h) (ZP.≤-reflexive (undo v)))
    where
    open import Data.Integer.Base using (-_)
    undo : ∀ z → z + w + (- w) ≡ z
    undo z = PE.trans (ZP.+-assoc z w (- w)) (PE.trans (PE.cong (λ q → z + q) (ZP.+-inverseʳ w)) (ZP.+-identityʳ z))

trunc-criterion : ∀ t a b → T a ≡ T b →
                  (excess t a ≤ᶻ excess t b → trunc t b ≤ᶻ trunc t a)
                × (trunc t b ≤ᶻ trunc t a → excess t a ≤ᶻ excess t b)
trunc-criterion t a b tot = fwd , bwd
  where
  ea = excess t a ; eb = excess t b ; ta = trunc t a ; tb = trunc t b
  sa : ta + ea ≡ T a
  sa = trunc-excess t a
  sb : tb + eb ≡ T b
  sb = trunc-excess t b
  balance : tb + eb ≡ ta + ea
  balance = PE.trans sb (PE.trans (PE.sym tot) (PE.sym sa))
  fwd : ea ≤ᶻ eb → tb ≤ᶻ ta
  fwd h = cancelʳ-≤ tb ta eb (ZP.≤-trans (ZP.≤-reflexive balance) (ZP.+-monoʳ-≤ ta h))
  bwd : tb ≤ᶻ ta → ea ≤ᶻ eb
  bwd h = cancelʳ-≤ ea eb ta (ZP.≤-trans (ZP.≤-reflexive (PE.trans (ZP.+-comm ea ta) (PE.sym balance)))
            (ZP.≤-trans (ZP.+-monoˡ-≤ eb h) (ZP.≤-reflexive (ZP.+-comm ta eb))))

------------------------------------------------------------------------
-- Convex piecewise-linear functionals as nonnegative hinge combinations.

-- A functional is given by a list of (weight, threshold) pairs and an affine coefficient.
Hinges : Set
Hinges = List (ℤ × ℤ)

hinge : Hinges → List ℤ → ℤ
hinge [] γ = 0ℤ
hinge ((w , t) ∷ hs) γ = w * excess t γ + hinge hs γ

Nonneg : Hinges → Set
Nonneg [] = ⊤
Nonneg ((w , _) ∷ hs) = (0ℤ ≤ᶻ w) × Nonneg hs

hinge-mono : ∀ hs → Nonneg hs → ∀ {a b} → (∀ t → excess t a ≤ᶻ excess t b) → hinge hs a ≤ᶻ hinge hs b
hinge-mono [] _ _ = ZP.≤-refl
hinge-mono ((w , t) ∷ hs) (0≤w , nn) dom =
  ZP.+-mono-≤ (ZP.*-monoˡ-≤-nonNeg w (dom t)) (hinge-mono hs nn dom)
  where instance _ = Data.Integer.Base.nonNegative 0≤w

-- With the affine term c·deg, which is constant at equal totals.
functional : ℤ → Hinges → List ℤ → ℤ
functional c hs γ = c * T γ + hinge hs γ

functional-mono : ∀ c hs → Nonneg hs → ∀ {a b} → T a ≡ T b →
                  (∀ t → excess t a ≤ᶻ excess t b) → functional c hs a ≤ᶻ functional c hs b
functional-mono c hs nn tot dom = ZP.+-mono-≤ (ZP.≤-reflexive (PE.cong (c *_) tot)) (hinge-mono hs nn dom)
