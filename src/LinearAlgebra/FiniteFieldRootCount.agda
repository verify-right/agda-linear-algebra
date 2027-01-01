{-# OPTIONS --safe --without-K #-}
-- A field has at most d roots of X^d − 1 (d ≥ 1).
--
-- X^d − 1 is the polynomial −1 + X^d, with coefficient list (−1) ∷ 0, …, 0, 1 (`xm1`). Its
-- degree is d (`xm1-degree`), and every x with x^d = 1 is a root (`root`). The bound on the
-- number of distinct roots of a nonzero polynomial, `Algebra.Polynomial.Roots.Domain.roots-bound`,
-- then gives the count (`roots-count`).
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1 (a polynomial
--   of degree d over a field has at most d roots); R. Lidl and H. Niederreiter, Finite Fields,
--   2nd ed., 1997, Chapter 2 (X^d − 1 has at most d roots in a field). Theorem number not checked.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s)
open import Data.List.Base using (List; _∷_; []; _++_; replicate; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (Σ)

module LinearAlgebra.FiniteFieldRootCount {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (+-identityˡ; +-identityʳ; zeroʳ; -‿inverseˡ; semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Polynomial.Base isField using (Poly; eval; coeff)
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.Roots isField _≟_ as R
open import LinearAlgebra.FieldIntegral isField inverse using (integral)

-- The coefficients 0, …, 0, 1 of X^k (length k + 1).
rep-top : ℕ → Poly
rep-top k = replicate k 𝟘 ++ (𝟙 ∷ [])

-- X^(suc k) − 1.
xm1 : ℕ → Poly
xm1 k = (⊖ 𝟙) ∷ rep-top k

coeff-top-self : ∀ k → coeff (rep-top k) k ≡ 𝟙
coeff-top-self zero = refl
coeff-top-self (suc k) = coeff-top-self k

coeff-top-above : ∀ k n → k < n → coeff (rep-top k) n ≡ 𝟘
coeff-top-above zero (suc n) _ = refl
coeff-top-above (suc k) (suc n) (s≤s lt) = coeff-top-above k n lt

coeff-xm1-self : ∀ k → coeff (xm1 k) (suc k) ≡ 𝟙
coeff-xm1-self k = coeff-top-self k

coeff-xm1-above : ∀ k m → suc k < m → coeff (xm1 k) m ≡ 𝟘
coeff-xm1-above k (suc m) (s≤s lt) = coeff-top-above k m lt

xm1-degree : ∀ k → Deg.Degree (xm1 k) (suc k)
xm1-degree k = Deg.degree-at (λ z → nontrivial (trans (sym (coeff-xm1-self k)) z))
  (λ m lt → coeff-xm1-above k m lt)

-- eval (X^k) x = x^k.
eval-rep : ∀ k x → eval (rep-top k) x ≡ x ^ k
eval-rep zero x = trans (cong (𝟙 ⊕_) (zeroʳ x)) (+-identityʳ 𝟙)
eval-rep (suc k) x = trans (+-identityˡ _) (cong (x ⊗_) (eval-rep k x))

-- x^(suc k) = 1 gives a root of X^(suc k) − 1.
root : ∀ k x → x ^ suc k ≡ 𝟙 → eval (xm1 k) x ≡ 𝟘
root k x xk = trans (cong (λ y → (⊖ 𝟙) ⊕ (x ⊗ y)) (eval-rep k x))
  (trans (cong ((⊖ 𝟙) ⊕_) xk) (-‿inverseˡ 𝟙))

module D = R.Domain nontrivial integral

-- At most d elements of a field satisfy x^d = 1 (d ≥ 1).
roots-count : ∀ {d} → 0 < d → (L : List A) → Unique L → All (λ x → x ^ d ≡ 𝟙) L → length L ≤ d
roots-count {zero} ()
roots-count {suc k} _ L uniq all =
  D.roots-bound L (xm1-degree k) uniq (All.map (λ {x} xd → root k x xd) all)
