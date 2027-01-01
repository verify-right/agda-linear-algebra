{-# OPTIONS --safe --without-K #-}
-- Res(π, f) = N(f(x)) and N_r(f(x)) = Res(π, f)^(r/e) for a root x of π.
--
-- Let K be a field containing F_q (q = p + 1), and φ(y) = y^q. Assume that φ is additive
-- (true when q is a power of the characteristic), and that f has coefficients fixed by φ.
-- Let x ∈ K with φ^e(x) = x, and let π be monic of degree e = m + 1 with
--   π = Π_{i<e} (X − φ^i x)       (`Vieta`; it holds for the minimal polynomial of x over F_q).
-- Write N_r(y) = y^(1+q+⋯+q^(r−1)) (`LinearAlgebra.FiniteFieldNormCharacter.norm`). Then
--   * `eval-frob`:    f(φ y) = φ(f y);
--   * `res-conjugates`: Res(π, f) = N_e(f(x)), the product of f over the conjugates of x,
--     where Res(π, f) = det f(C_π) is the norm of f in F_q[X]/(π)
--     (`Matrix.ResultantBridge.column`: f(C_π) is the matrix of multiplication by f);
--   * `norm-periodic`: if y^(q^e) = y then N_(t·e)(y) = N_e(y)^t;
--   * `norm-res`: N_(t·e)(f(x)) = Res(π, f)^t, including f(x) = 0.
-- The hypothesis `Vieta` is the only place where irreducibility of π enters: that the conjugates
-- x, x^q, …, x^(q^(e−1)) are distinct roots of π and therefore all of them is not proved here.
-- The determinant convention is `Matrix.ResultantRoot.Shifted.det-companion-shift`:
-- det(C − αI) = (−1)^d f(α); `Matrix.ResultantRoot.Symmetry.res-symmetry` converts
-- Res(f, b) into (−1)^(d·deg b) Res(b, f).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.23 (the norm
--   is the product of the conjugates) and Definition 2.22; S. Lang, Algebra, rev. 3rd ed., GTM 211,
--   Chapter VI, §5 (norm of the quotient algebra) and Chapter IV, §8 (resultant).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Data.Product.Base using (Σ; _,_)
open import Data.Nat.Base as ℕ using (ℕ)

module LinearAlgebra.FiniteFieldResultantNorm {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (p : ℕ)
  where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as ℕP
import Data.Nat.Solver
open Data.Nat.Solver.+-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; eval; _≈ₚ_; ≈-sym; ≈-trans; polyRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-identityˡ; *-identityʳ; zeroˡ; zeroʳ; commutativeSemiring; *-assoc; *-comm; +-identityˡ; distribˡ) renaming (Carrier to K)
import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring as E
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using () renaming (_^_ to _^ᴬ_)
open import LinearAlgebra.FiniteFieldNormCharacter isField inverse nontrivial using (geom; norm; norm-suc)
import Matrix.Resultant as Resultant
open import Matrix.ResultantRoot isField using (Split; lin; prod; linProd; prodEval)
open import Matrix.ResultantFactors isField using (res-factors)

private
  q = suc p
  φ : K → K
  φ y = y ^ᴬ q

  -- Powers of the geometric exponent: s_(a+b) = s_a + q^a·s_b.
  geom-add : ∀ a b → geom p (a + b) ≡ geom p a + q ^ a * geom p b
  geom-add zero b = sym (ℕP.*-identityˡ (geom p b))
  geom-add (suc a) b = trans (cong (λ z → 1 + q * z) (geom-add a b))
    (solve 4 (λ q g qa gb → con 1 :+ q :* (g :+ qa :* gb) := (con 1 :+ q :* g) :+ (q :* qa) :* gb) refl q (geom p a) (q ^ a) (geom p b))

  -- N_(a+b)(y) = N_a(y)·N_b(y) when y is fixed by φ^a.
  norm-add : ∀ a b y → y ^ᴬ (q ^ a) ≡ y → norm p (a + b) y ≡ norm p a y ⊗ norm p b y
  norm-add a b y h = trans (cong (y ^ᴬ_) (geom-add a b))
    (trans (E.^-homo-* y (geom p a) (q ^ a * geom p b))
    (cong (norm p a y ⊗_) (trans (sym (E.^-assocʳ y (q ^ a) (geom p b))) (cong (_^ᴬ geom p b) h))))

  -- N_(t·e)(y) = N_e(y)^t when y is fixed by φ^e.
  norm-periodic : ∀ e t y → y ^ᴬ (q ^ e) ≡ y → norm p (t * e) y ≡ norm p e y ^ᴬ t
  norm-periodic e zero y h = refl
  norm-periodic e (suc t) y h = trans (norm-add e (t * e) y h) (cong (norm p e y ⊗_) (norm-periodic e t y h))

module _ (frob-add : ∀ a b → (a ⊕ b) ^ᴬ q ≡ (a ^ᴬ q) ⊕ (b ^ᴬ q)) where

  -- Coefficients fixed by φ.
  Fixed : Poly → Set
  Fixed = All (λ c → c ^ᴬ q ≡ c)

  -- f(φ y) = φ(f(y)).
  eval-frob : ∀ f → Fixed f → ∀ y → eval f (y ^ᴬ q) ≡ eval f y ^ᴬ q
  eval-frob [] [] y = sym (zeroˡ _)
  eval-frob (c ∷ f) (fc ∷ ff) y = trans (cong (λ t → c ⊕ ((y ^ᴬ q) ⊗ t)) (eval-frob f ff y))
    (sym (trans (frob-add c (y ⊗ eval f y)) (cong₂ _⊕_ fc (E.^-distrib-* y (eval f y) q))))

  -- f(y^(q^k)) = f(y)^(q^k).
  eval-frob-pow : ∀ f → Fixed f → ∀ k y → eval f (y ^ᴬ (q ^ k)) ≡ eval f y ^ᴬ (q ^ k)
  eval-frob-pow f ff zero y = trans (cong (eval f) (*-identityʳ y)) (sym (*-identityʳ (eval f y)))
  eval-frob-pow f ff (suc k) y = trans (cong (eval f) (sym (E.^-assocʳ y q (q ^ k))))
    (trans (eval-frob-pow f ff k (y ^ᴬ q))
    (trans (cong (_^ᴬ (q ^ k)) (eval-frob f ff y)) (E.^-assocʳ (eval f y) q (q ^ k))))

  -- N_e(φ y) = φ(N_e y).
  norm-frob : ∀ e y → norm p e (y ^ᴬ q) ≡ norm p e y ^ᴬ q
  norm-frob e y = trans (E.^-assocʳ y q (geom p e))
    (trans (cong (y ^ᴬ_) (ℕP.*-comm q (geom p e))) (sym (E.^-assocʳ y (geom p e) q)))

  -- The conjugates x, φx, …, φ^(e−1) x.
  conj : ℕ → K → List K
  conj zero x = []
  conj (suc e) x = x ∷ conj e (x ^ᴬ q)

  -- Π f(αᵢ) over the conjugates = N_e(f(x)).
  prodEval-conj : ∀ f → Fixed f → ∀ e x → prodEval (conj e x) f ≡ norm p e (eval f x)
  prodEval-conj f ff zero x = refl
  prodEval-conj f ff (suc e) x = trans (cong (eval f x ⊗_) (trans (prodEval-conj f ff e (x ^ᴬ q))
    (trans (cong (norm p e) (eval-frob f ff x)) (norm-frob e (eval f x)))))
    (sym (norm-suc p e (eval f x)))

  -- The conjugates are the roots of a split polynomial of degree e + 1.
  conj-split : ∀ e x → Σ (ℕ → K) λ g → Split (conj (suc e) x) e g
  conj-split zero x = _ , lin x
  conj-split (suc e) x with conj-split e (x ^ᴬ q)
  ... | g , s = _ , prod (lin x) s

  -- Res(π, f) = N_e(f(x)) when π = Π (X − φ^i x).
  res-conjugates : ∀ m x {g} → Resultant.monic isField m g ≈ₚ linProd (conj (suc m) x) →
    ∀ f → Fixed f → Resultant.res isField m g f ≡ norm p (suc m) (eval f x)
  res-conjugates m x Vieta f ff = trans (res-factors (Σ.proj₂ (conj-split m x)) Vieta f) (prodEval-conj f ff (suc m) x)
    where import Data.Product.Base as Σ

  -- N_(t·e)(f(x)) = Res(π, f)^t, for x with φ^e x = x.
  norm-res : ∀ m x {g} → Resultant.monic isField m g ≈ₚ linProd (conj (suc m) x) →
    x ^ᴬ (q ^ suc m) ≡ x → ∀ f → Fixed f → ∀ t →
    norm p (t * suc m) (eval f x) ≡ Resultant.res isField m g f ^ᴬ t
  norm-res m x Vieta xe f ff t = trans (norm-periodic (suc m) t (eval f x)
      (trans (sym (eval-frob-pow f ff (suc m) x)) (cong (eval f) xe)))
    (cong (_^ᴬ t) (sym (res-conjugates m x Vieta f ff)))
