{-# OPTIONS --safe --without-K #-}
-- Monic polynomials of a given degree, and their coefficient vectors.
--
-- `Monic p d` says coeff p d = 1 and coeff p i = 0 for i > d. Over any
-- commutative ring:
--   * `monic-mul`: Monic p a → Monic q b → Monic (p q) (a + b);
--   * `monicPoly v` = v₀ + … + v_{d−1}X^(d−1) + X^d for v : Vec R d is monic of
--     degree d, and every monic polynomial of degree d is ≈ₚ to one;
--   so a monic polynomial is the same data as a coefficient vector, with no
--   proof field.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
module Matrix.PolynomialMonic {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Vec.Base as V using (Vec; toList)
import Data.Fin.Base
import Data.Fin.Properties
import Data.Vec.Properties
import Relation.Binary.Definitions
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
private module K = CommutativeRing Ring

record Monic (p : Poly) (d : ℕ) : Set where
  constructor monic-of
  field
    top : coeff p d ≡ 1#
    above : ∀ i → d < i → coeff p i ≡ 0#
open Monic public

monic-≈ : ∀ {p q d} → p ≈ₚ q → Monic p d → Monic q d
monic-≈ e M = monic-of (trans (sym (at e _)) (top M)) (λ i lt → trans (sym (at e i)) (above M i lt))

monic-mul : ∀ a {b p q} → Monic p a → Monic q b → Monic (p *ₚ q) (a ℕ.+ b)
monic-mul zero {b} {p} {q} P Q = monic-≈ (≈-sym (≈-trans (*-cong p≈1 ≈-refl) (Q′ q))) Q
  where
  p≈1 : p ≈ₚ const 1#
  p≈1 = coeffs go
    where
    go : ∀ i → coeff p i ≡ coeff (const 1#) i
    go zero = top P
    go (suc i) = above P (suc i) (s≤s z≤n)
  Q′ : ∀ q → const 1# *ₚ q ≈ₚ q
  Q′ q = CommutativeRing.*-identityˡ polyRing q
monic-mul (suc a) {b} {[]} {q} P Q = monic-of (trans refl (top P)) (λ i _ → refl)
monic-mul (suc a) {b} {x ∷ p} {q} P Q = monic-of topℓ (λ { (suc i) (s≤s lt) → high i lt })
  where
  P′ : Monic p a
  P′ = monic-of (top P) (λ i lt → above P (suc i) (s≤s lt))
  IH = monic-mul a P′ Q
  step : ∀ i → coeff ((x ∷ p) *ₚ q) (suc i) ≡ x ⊗ coeff q (suc i) + coeff (p *ₚ q) i
  step i = trans (coeff-*-cons x p q (suc i)) refl
  topℓ : coeff ((x ∷ p) *ₚ q) (suc (a ℕ.+ b)) ≡ 1#
  topℓ = trans (step (a ℕ.+ b)) (trans (cong₂ _+_ (trans (cong (x ⊗_) (above Q _ (s≤s (ℕP.m≤n+m b a)))) (K.zeroʳ _)) (top IH)) (K.+-identityˡ 1#))
  high : ∀ i → a ℕ.+ b < i → coeff ((x ∷ p) *ₚ q) (suc i) ≡ 0#
  high i lt = trans (step i) (trans (cong₂ _+_ (trans (cong (x ⊗_) (above Q _ (ℕP.≤-trans (s≤s (ℕP.m≤n+m b a)) (s≤s (ℕP.<⇒≤ lt))))) (K.zeroʳ _)) (above IH i lt)) (K.+-identityˡ 0#))

------------------------------------------------------------------------
-- Coefficient vectors.

monicPoly : ∀ {d} → Vec R d → Poly
monicPoly v = toList v ++ (1# ∷ [])

coeff-monicPoly-top : ∀ {d} (v : Vec R d) → coeff (monicPoly v) d ≡ 1#
coeff-monicPoly-top V.[] = refl
coeff-monicPoly-top (x V.∷ v) = coeff-monicPoly-top v

coeff-monicPoly-above : ∀ {d} (v : Vec R d) i → d < i → coeff (monicPoly v) i ≡ 0#
coeff-monicPoly-above V.[] (suc i) _ = refl
coeff-monicPoly-above (x V.∷ v) (suc i) (s≤s lt) = coeff-monicPoly-above v i lt

monic-monicPoly : ∀ {d} (v : Vec R d) → Monic (monicPoly v) d
monic-monicPoly v = monic-of (coeff-monicPoly-top v) (coeff-monicPoly-above v)

-- Every monic polynomial of degree d is its coefficient vector below d.
coeff-monicPoly-below : ∀ {d} (v : Vec R d) (i : Data.Fin.Base.Fin d) → coeff (monicPoly v) (Data.Fin.Base.toℕ i) ≡ V.lookup v i
coeff-monicPoly-below (x V.∷ v) Data.Fin.Base.zero = refl
coeff-monicPoly-below (x V.∷ v) (Data.Fin.Base.suc i) = coeff-monicPoly-below v i

monic-vector : ∀ {d p} → Monic p d → monicPoly (V.tabulate (λ (i : Data.Fin.Base.Fin d) → coeff p (Data.Fin.Base.toℕ i))) ≈ₚ p
monic-vector {d} {p} M = coeffs go
  where
  v = V.tabulate (λ (i : Data.Fin.Base.Fin d) → coeff p (Data.Fin.Base.toℕ i))
  go : ∀ i → coeff (monicPoly v) i ≡ coeff p i
  go i with ℕP.<-cmp i d
  ... | Relation.Binary.Definitions.tri< lt _ _ =
    trans (cong (coeff (monicPoly v)) (sym (Data.Fin.Properties.toℕ-fromℕ< lt)))
     (trans (coeff-monicPoly-below v (Data.Fin.Base.fromℕ< lt))
      (trans (Data.Vec.Properties.lookup∘tabulate _ (Data.Fin.Base.fromℕ< lt))
        (cong (coeff p) (Data.Fin.Properties.toℕ-fromℕ< lt))))
  ... | Relation.Binary.Definitions.tri≈ _ refl _ = trans (coeff-monicPoly-top v) (sym (top M))
  ... | Relation.Binary.Definitions.tri> _ _ gt = trans (coeff-monicPoly-above v i gt) (sym (above M i gt))
