{-# OPTIONS --safe --without-K #-}
-- The norm of a finite field extension as a power, and the compatibility of the power tests for the
-- quadratic character.
--
-- Let F have q = p + 1 elements and K be a field containing F (only the ring structure of K is used
-- here). For r ≥ 1 put s_r = 1 + q + ⋯ + q^(r−1) (`geom`) and N_r(x) = x^(s_r) (`norm`). Since
--   s_(r+1) = 1 + q·s_r,   N_(r+1)(x) = x · N_r(x)^q,
-- N_r(x) = x · x^q ⋯ x^(q^(r−1)) is the product of the Frobenius conjugates of x (`norm-suc`).
-- The identity (q − 1)·s_r + 1 = q^r (`geom-pred`) gives, for q = 2h + 1 and q^r = 2H + 1,
--   (N_r x)^h = x^(h·s_r) = x^H     (`euler-norm`),
-- where h = (q−1)/2 is the Euler exponent of F and H = (q^r−1)/2 that of a field with q^r elements.
-- So N_r x is a nonzero square of F exactly when x is a nonzero square of a field with q^r elements
-- (`norm-nonzero`, `euler-norm`).
-- This is the exponent identity of the point-count argument for y² = f(x); it is a proved statement
-- about powers in any commutative ring. That N_r of an element of K = F_(q^r) lies in F is
-- `FiniteFieldTower.embed-fixed` applied to the Frobenius; it is not used here.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Definition 2.22 (norm) and
--   Theorem 2.23 (the norm is the product of the conjugates and maps onto F).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Data.Product.Base using (Σ; _,_)
open import Data.Empty using (⊥-elim)

module LinearAlgebra.FiniteFieldNormCharacter {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as ℕP
import Data.Nat.Solver
open Data.Nat.Solver.+-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-identityˡ; *-identityʳ; zeroˡ; zeroʳ; commutativeSemiring)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring
  using () renaming (_^_ to _^ᴬ_)
import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring as E
open import LinearAlgebra.FieldIntegral isField inverse using (integral)

module _ (p : ℕ) where
  private q = suc p

  -- s_r = 1 + q + ⋯ + q^(r−1).
  geom : ℕ → ℕ
  geom zero = 0
  geom (suc r) = 1 + q * geom r

  -- (q − 1)·s_r + 1 = q^r.
  geom-pred : ∀ r → p * geom r + 1 ≡ q ^ r
  geom-pred zero = cong (_+ 1) (ℕP.*-zeroʳ p)
  geom-pred (suc r) = trans
    (solve 2 (λ p g → p :* (con 1 :+ (con 1 :+ p) :* g) :+ con 1 := (con 1 :+ p) :* (p :* g :+ con 1)) refl p (geom r))
    (cong (q *_) (geom-pred r))

  -- N_r(x) = x^(s_r).
  norm : ℕ → A → A
  norm r x = x ^ᴬ geom r

  -- N_(r+1)(x) = x · N_r(x)^q: the new conjugate is the q-th power of the old norm.
  norm-suc : ∀ r x → norm (suc r) x ≡ x ⊗ (norm r x ^ᴬ q)
  norm-suc r x = cong (x ⊗_) (trans (cong (x ^ᴬ_) (ℕP.*-comm q (geom r)))
    (sym (E.^-assocʳ x (geom r) q)))

  -- If h + h = p and H + H + 1 = q^r, then h·s_r = H.
  half-geom : ∀ h H r → h + h ≡ p → H + H + 1 ≡ q ^ r → geom r * h ≡ H
  half-geom h H r hp HH = ℕP.*-cancelˡ-≡ _ _ 2 (ℕP.+-cancelʳ-≡ 1 _ _
    (trans (trans (solve 2 (λ g h → con 2 :* (g :* h) :+ con 1 := (h :+ h) :* g :+ con 1) refl (geom r) h)
      (trans (cong (λ z → z * geom r + 1) hp) (geom-pred r)))
      (trans (sym HH) (solve 1 (λ H → H :+ H :+ con 1 := con 2 :* H :+ con 1) refl H))))

  -- (N_r x)^h = x^H: the Euler power test of F at N_r x is the test of x in a field with q^r elements.
  euler-norm : ∀ h H r → h + h ≡ p → H + H + 1 ≡ q ^ r → ∀ x → (norm r x ^ᴬ h) ≡ x ^ᴬ H
  euler-norm h H r hp HH x = trans (E.^-assocʳ x (geom r) h) (cong (x ^ᴬ_) (half-geom h H r hp HH))

  -- N_r(x) = 0 iff x = 0, for r ≥ 1.
  pow-nonzero : ∀ n {x} → x ≢ 𝟘 → x ^ᴬ n ≢ 𝟘
  pow-nonzero zero _ e = nontrivial e
  pow-nonzero (suc n) x≢0 = integral x≢0 (pow-nonzero n x≢0)

  pow-zero : ∀ n {x} → x ≡ 𝟘 → x ^ᴬ suc n ≡ 𝟘
  pow-zero n {x} e = trans (cong (_⊗ (x ^ᴬ n)) e) (zeroˡ _)

  norm-nonzero : ∀ r {x} → x ≢ 𝟘 → norm r x ≢ 𝟘
  norm-nonzero r = pow-nonzero (geom r)

  norm-zero : ∀ r {x} → x ≡ 𝟘 → norm (suc r) x ≡ 𝟘
  norm-zero r = pow-zero (q * geom r)
