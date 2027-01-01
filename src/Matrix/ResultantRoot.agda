{-# OPTIONS --safe --without-K #-}
-- Resultants with a linear polynomial: Res(X − α, p) = p(α), and the sign rule
-- det(C − αI) = (−1)^d f(α).
--
-- Over any commutative ring, with Res(f, p) = det p(C_f) (`Matrix.Resultant.res`):
--   * `res-linear`: for g of any kind, Res(X + g₀, p) = p(−g₀);
--   * `det-companion-shift`: for monic f of degree d = m + 1 with companion
--     matrix C, det(C − αI) = (−1)^d f(α);
--   * `res-root`: Res(f, X − α) = (−1)^d f(α) = (−1)^d Res(X − α, f);
--   * `Split`, `res-split`: if b is a product of n linear factors X − αᵢ,
--     Res(b, p) = Π p(αᵢ), by `Matrix.ResultantBridgeProduct.res-mul-first`;
--   * `Symmetry.res-symmetry`: Res(f, b) = (−1)^(d·n) Res(b, f) for such b.
-- Proof of `det-companion-shift`: evaluate det(X·I − C) = f
-- (`Matrix.CompanionCharPoly.det-companion`) at α with `det-eval`, then
-- scale all rows by −1.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8 (resultant) and Chapter XIV, §3 (characteristic polynomial).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using ()
module Matrix.ResultantRoot {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
import Matrix.Resultant as Resultant
import Matrix.Companion as Companion
import Matrix.CompanionCharPoly isRing as CCP
open import Algebra.FreeAlgebraNormBlock using (module Evaluation)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Matrix.Determinant Ring using (det; det-cong; det-row-scale; ∏)
open import Matrix.Determinant.Triangular Ring using (upper)
open import Matrix.Base (CommutativeRing.semiring Ring) using (I; _≋_)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_; con)
import Matrix.Base (CommutativeRing.semiring polyRing) as PM
private
  module K = CommutativeRing Ring
  module EV = Evaluation Ring
  module Q = CommutativeRing polyRing
open import Algebra.Properties.Ring K.ring using (-‿involutive)

module Linear (g : ℕ → R) where
  open import Matrix.Companion Ring 0 g using (C)
  open import Matrix.Evaluation isRing C using (ev)
  open import Matrix.Base (CommutativeRing.semiring Ring) using (sum)

  -- The companion matrix of X + g₀ is (−g₀).
  C-linear : C F.zero F.zero ≡ ⊖ g 0
  C-linear = trans (K.+-identityˡ _) (K.*-identityʳ _)

  ev-linear : ∀ p → ev p F.zero F.zero ≡ eval p (⊖ g 0)
  ev-linear [] = refl
  ev-linear (a ∷ p) = cong₂ _⊕_ (K.*-identityʳ a)
    (trans (K.+-identityʳ _) (cong₂ _⊗_ C-linear (ev-linear p)))

  res-linear : ∀ p → Resultant.res isRing 0 g p ≡ eval p (⊖ g 0)
  res-linear p = trans (upper (ev p) (λ { F.zero F.zero () })) (trans (K.*-identityʳ _) (ev-linear p))

private
  ∏-const : ∀ n r → ∏ {n} (λ _ → r) ≡ r ^ n
  ∏-const zero r = refl
  ∏-const (suc n) r = cong (r ⊗_) (∏-const n r)

  eval-X : ∀ r → eval X r ≡ r
  eval-X r = trans (K.+-identityˡ _) (trans (cong (r *_) (trans (cong (1# +_) (K.zeroʳ r)) (K.+-identityʳ 1#))) (K.*-identityʳ r))

  eval-I : ∀ {n} (i j : Fin n) r → eval (PM.I i j) r ≡ I i j
  eval-I F.zero F.zero r = EV.eval-const 𝟙 r
  eval-I F.zero (F.suc j) r = refl
  eval-I (F.suc i) F.zero r = refl
  eval-I (F.suc i) (F.suc j) r = eval-I i j r

module Shifted (m : ℕ) (g : ℕ → R) where
  open Companion Ring m g using (C)
  open import Matrix.Evaluation isRing C using (ev; ev-const; ∙-identityʳ; ∙-cong)
  private f₀ = Resultant.monic isRing m g

  -- α·I − C.
  αI−C : R → Fin (suc m) → Fin (suc m) → R
  αI−C α i j = α * I i j + - C i j

  eval-XI−C : ∀ α i j → eval (CCP.XI−C m g i j) α ≡ αI−C α i j
  eval-XI−C α i j = trans (EV.eval-+ (X *ₚ PM.I i j) (-ₚ const (C i j)) α)
    (cong₂ _⊕_ (trans (EV.eval-* X (PM.I i j) α) (cong₂ _⊗_ (eval-X α) (eval-I i j α)))
      (trans (EV.eval-neg (const (C i j)) α) (cong ⊖_ (EV.eval-const (C i j) α))))

  -- det(α·I − C) = f(α).
  det-αI−C : ∀ α → det (αI−C α) ≡ eval f₀ α
  det-αI−C α = trans (sym (det-cong (eval-XI−C α)))
    (trans (sym (EV.det-eval (CCP.XI−C m g) α)) (EV.eval-cong α (CCP.det-companion m g)))

  -- (X − α)(C) = C − α·I.
  ev-X−α : ∀ α i j → ev (- α ∷ 1# ∷ []) i j ≡ C i j + (- α) * I i j
  ev-X−α α i j = trans (cong₂ _+_ refl (trans (∙-cong {A = C} {A′ = C} (λ _ _ → refl) step i j) (∙-identityʳ C i j)))
    (K.+-comm _ _)
    where
    step : ev (1# ∷ []) ≋ I
    step a b = trans (ev-const 1# a b) (K.*-identityˡ _)

  -- det(C − α·I) = (−1)^d f(α).
  det-companion-shift : ∀ α → det (λ i j → C i j + (- α) * I i j) ≡ ((- 1#) ^ suc m) * eval f₀ α
  det-companion-shift α =
    trans (det-cong {M = λ i j → C i j + (- α) * I i j} {N = λ i j → - 1# * αI−C α i j} flip)
    (trans (det-row-scale (λ _ → - 1#) (αI−C α))
    (cong₂ _*_ (∏-const (suc m) (- 1#)) (det-αI−C α)))
    where
    flip : ∀ i j → C i j + (- α) * I i j ≡ - 1# * αI−C α i j
    flip i j = solve 3 (λ c a δ → c :+ :- a :* δ := :- con (ℤ.+ 1) :* (a :* δ :+ :- c)) refl (C i j) α (I i j)

  -- Res(f, X − α) = (−1)^d f(α).
  res-root : ∀ α → Resultant.res isRing m g (- α ∷ 1# ∷ []) ≡ ((- 1#) ^ suc m) * eval f₀ α
  res-root α = trans (det-cong {M = ev (- α ∷ 1# ∷ [])} {N = λ i j → C i j + (- α) * I i j} (ev-X−α α)) (det-companion-shift α)

------------------------------------------------------------------------
-- Monic polynomials that are products of linear factors.

import Matrix.ResultantBridgeProduct as BP
import Matrix.ResultantBridge as Bridge
import Data.Nat.Properties as ℕP

-- The polynomial Π (X − αᵢ) and the product of the values p(αᵢ).
linProd : List R → Poly
linProd [] = const 1#
linProd (α ∷ as) = (- α ∷ 1# ∷ []) *ₚ linProd as

prodEval : List R → Poly → R
prodEval [] p = 1#
prodEval (α ∷ as) p = eval p α * prodEval as p

-- `Split as m g`: the monic polynomial of degree m + 1 with lower coefficients g
-- is built from the linear factors X − α, α ∈ as, by products.
data Split : List R → ℕ → (ℕ → R) → Set where
  lin : ∀ α → Split (α ∷ []) 0 (λ _ → - α)
  prod : ∀ {as bs m k g₁ g₂} → Split as m g₁ → Split bs k g₂ → Split (as ++ bs) (m ℕ.+ suc k) (BP.g isRing m k g₁ g₂)

prodEval-++ : ∀ as bs p → prodEval (as ++ bs) p ≡ prodEval as p * prodEval bs p
prodEval-++ [] bs p = sym (K.*-identityˡ _)
prodEval-++ (α ∷ as) bs p = trans (cong (eval p α *_) (prodEval-++ as bs p)) (sym (K.*-assoc _ _ _))

-- Res(b, p) = Π p(αᵢ) over the roots αᵢ of b.
res-split : ∀ {as m g} (s : Split as m g) p → Resultant.res isRing m g p ≡ prodEval as p
res-split (lin α) p = trans (Linear.res-linear (λ _ → - α) p)
  (trans (cong (eval p) (-‿involutive α)) (sym (trans (cong (eval p α *_) refl) (K.*-identityʳ _))))
res-split (prod {as} {bs} {m} {k} {g₁} {g₂} s t) p =
  trans (BP.res-mul-first isRing m k g₁ g₂ p)
    (trans (cong₂ _*_ (res-split s p) (res-split t p)) (sym (prodEval-++ as bs p)))

-- The monic polynomial of a split is Π (X − αᵢ).
split-monic : ∀ {as m g} → Split as m g → Resultant.monic isRing m g ≈ₚ linProd as
split-monic (lin α) = ≈-sym (Q.*-identityʳ _)
split-monic (prod {as} {bs} {m} {k} {g₁} {g₂} s t) = ≈-trans (BP.monic-product isRing m k g₁ g₂)
  (≈-trans (Q.*-cong (split-monic s) (split-monic t)) (≈-sym (linProd-++ as bs)))
  where
  linProd-++ : ∀ as bs → linProd (as ++ bs) ≈ₚ linProd as *ₚ linProd bs
  linProd-++ [] bs = ≈-sym (Q.*-identityˡ _)
  linProd-++ (α ∷ as) bs = ≈-trans (Q.*-congˡ { - α ∷ 1# ∷ [] } (linProd-++ as bs)) (≈-sym (Q.*-assoc (- α ∷ 1# ∷ []) (linProd as) (linProd bs)))

private
  pow-+ : ∀ x a b → x ^ (a ℕ.+ b) ≡ x ^ a * x ^ b
  pow-+ x zero b = sym (K.*-identityˡ _)
  pow-+ x (suc a) b = trans (cong (x *_) (pow-+ x a b)) (sym (K.*-assoc x _ _))

  swap : ∀ a b x y → (a * b) * (x * y) ≡ (a * x) * (b * y)
  swap a b x y = solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y)) refl a b x y

module Symmetry (m₀ : ℕ) (g₀ : ℕ → R) where
  private
    f₀ = Resultant.monic isRing m₀ g₀
    d = suc m₀
  open Shifted m₀ g₀ using (res-root)

  -- Res(f₀, b) = (−1)^(d·deg b) · Res(b, f₀) when b is a product of linear factors.
  res-symmetry : ∀ {as m g} (s : Split as m g) →
    Resultant.res isRing m₀ g₀ (Resultant.monic isRing m g) ≡ ((- 1#) ^ (d ℕ.* suc m)) * Resultant.res isRing m g f₀
  res-symmetry (lin α) = trans (res-root α)
    (cong₂ _*_ (cong ((- 1#) ^_) (sym (ℕP.*-identityʳ d))) (sym (trans (Linear.res-linear (λ _ → - α) f₀) (cong (eval f₀) (-‿involutive α)))))
  res-symmetry (prod {m = m} {k = k} {g₁ = g₁} {g₂ = g₂} s t) =
    trans (res-cong (BP.monic-product isRing m k g₁ g₂))
    (trans (Resultant.res-mul isRing m₀ g₀ (Resultant.monic isRing m g₁) (Resultant.monic isRing k g₂))
    (trans (cong₂ _*_ (res-symmetry s) (res-symmetry t))
    (trans (swap _ _ _ _)
    (trans (cong₂ _*_ (sym (trans (cong ((- 1#) ^_) (ℕP.*-distribˡ-+ d (suc m) (suc k))) (pow-+ (- 1#) (d ℕ.* suc m) (d ℕ.* suc k))))
                      (sym (BP.res-mul-first isRing m k g₁ g₂ f₀)))
      refl))))
    where open Bridge isRing m₀ g₀ using (res-cong)
