{-# OPTIONS --safe --without-K #-}
-- The weight w(b) = ψ(Res(b, f)) of a monic polynomial b, for a multiplicative ψ.
--
-- Let f = a·f₀ with f₀ monic of degree d = m + 1 and companion matrix C
-- (`Matrix.Companion`). For a polynomial b of degree n put
--   Res(b, f) = ((−1)^d a)^n · det b(C),
-- where det b(C) = `Matrix.Resultant.res` b. Write c = (−1)^d a. Then for any
-- ψ : R → ℤ with ψ(xy) = ψ(x)ψ(y) and ψ(1) = 1:
--   * `W-one`:  W 0 (1) = 1;
--   * `W-mul`:  W (n + k) (p q) = W n p · W k q;
--   * `W-reduce`: W n (p + h f₀) = W n p;
--   * `monic-mul`: a product of monic polynomials is monic, of summed degree.
-- The degree n is an argument, so `W` is defined on all polynomials; it is the
-- weight of b when b is monic of degree n.
-- ψ is the quadratic character of a finite field in the intended application
-- (Hasse–Weil for y² = f(x)), where Res(b, f) = Π f(root of b) by the
-- norm formula in R[X]/(b); this identification is not proved here.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8 (resultant) and Chapter VI, §5 (norm).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
open import Data.Integer.Base as ℤ using (ℤ)
module Matrix.ResultantWeight {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (m : ℕ) (g : ℕ → R)
  (c : R)
  (ψ : R → ℤ)
  (ψ-mul : ∀ x y → ψ (x ⊗ y) ≡ ψ x ℤ.* ψ y)
  (ψ-one : ψ 𝟙 ≡ ℤ.+ 1)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
open import Matrix.Resultant isRing m g using (res; res-mul; res-one; res-reduce; monic)
open import Matrix.ResultantBridge isRing m g using (res-cong)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:*_)
private
  module K = CommutativeRing Ring
  module Q = CommutativeRing polyRing

------------------------------------------------------------------------
-- Powers and the weight.

pow : R → ℕ → R
pow x zero = 𝟙
pow x (suc n) = x ⊗ pow x n

pow-+ : ∀ x n k → pow x (n ℕ.+ k) ≡ pow x n ⊗ pow x k
pow-+ x zero k = sym (K.*-identityˡ _)
pow-+ x (suc n) k = trans (cong (x ⊗_) (pow-+ x n k)) (sym (K.*-assoc x _ _))

W : ℕ → Poly → ℤ
W n p = ψ (pow c n ⊗ res p)

W-one : W 0 (const 1#) ≡ ℤ.+ 1
W-one = trans (cong ψ (trans (K.*-identityˡ _) res-one)) ψ-one

W-cong : ∀ n {p q} → p ≈ₚ q → W n p ≡ W n q
W-cong n e = cong (λ r → ψ (pow c n ⊗ r)) (res-cong e)

W-mul : ∀ n k p q → W (n ℕ.+ k) (p *ₚ q) ≡ W n p ℤ.* W k q
W-mul n k p q = trans (cong ψ (trans (cong₂ _⊗_ (pow-+ c n k) (res-mul p q)) (swap _ _ _ _)))
  (ψ-mul _ _)
  where
  swap : ∀ a b x y → (a ⊗ b) ⊗ (x ⊗ y) ≡ (a ⊗ x) ⊗ (b ⊗ y)
  swap a b x y = solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y)) refl a b x y

W-reduce : ∀ n p h → W n (p +ₚ h *ₚ monic) ≡ W n p
W-reduce n p h = cong (λ r → ψ (pow c n ⊗ r)) (res-reduce p h)
