{-# OPTIONS --safe --without-K #-}
-- Resultant with a monic polynomial, as the norm in R[X]/(f).
--
-- Let f = g₀ + … + g_m X^m + X^(m+1) be monic and C its companion matrix
-- (`Matrix.Companion`). For a polynomial p, the matrix p(C) represents
-- multiplication by p on R[X]/(f) in the basis 1, X, …, X^m: its column j
-- is p(C)·e_j = C^j·p(C)·e₀, and p(C)e₀ holds the coefficients of p mod f.
-- Since f(C) = 0 (`Matrix.Companion.companion-annihilates`), p ↦ p(C)
-- factors through R[X]/(f). Define Res(f, p) = det p(C). Then
--   * `res-mul`:    Res(f, p q) = Res(f, p) · Res(f, q);
--   * `res-one`:    Res(f, 1) = 1;
--   * `res-reduce`: Res(f, p + h f) = Res(f, p), so Res(f, ·) depends only
--     on the class of p modulo f.
-- These are the norm laws `Algebra.FiniteFree.norm-mul`, `norm-one` for
-- the algebra R[X]/(f), obtained here from `Matrix.Evaluation.ev-*` and
-- `det-mul`; over a field Res(f, p) = Π p(ρ) over the roots ρ of f
-- (not proved here).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8 (resultant) and Chapter VI, §5 (norm).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ)
module Matrix.Resultant {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (m : ℕ) (g : ℕ → R)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (suc)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong)
open import Matrix.Companion Ring m g using (C; H; companion-annihilates; n)
open import Matrix.Evaluation isRing C
open import Matrix.Determinant Ring using (det; det-mul; det-cong; det-identity)
open import Matrix.Base (CommutativeRing.semiring Ring) using (·-zeroʳ)
open CommutativeRing Ring using (zeroʳ) renaming (*-identityˡ to *-idˡ; +-identityʳ to +-idʳ)

-- The list g_j, g_{j+1}, …, 1 with k + 1 entries.
tail-poly : ℕ → ℕ → Poly
tail-poly ℕ.zero j = 1# ∷ []
tail-poly (suc k) j = g j ∷ tail-poly k (suc j)

-- f
monic : Poly
monic = tail-poly n 0

-- The Horner tails of the companion matrix are evaluations of tail-poly.
H-ev : ∀ k j → H k j ≋ ev (tail-poly k j)
H-ev ℕ.zero j a b = sym (trans (cong (λ x → (𝟙 ⊗ I a b) ⊕ x) (·-zeroʳ C a b)) (trans (+-idʳ _) (*-idˡ _)))
H-ev (suc k) j a b = cong (λ x → (g j ⊗ I a b) ⊕ x) (∙-cong {A = C} {A′ = C} (λ _ _ → refl) (H-ev k (suc j)) a b)

-- f(C) = 0.
ev-monic : ev monic ≋ O
ev-monic a b = trans (sym (H-ev n 0 a b)) (companion-annihilates a b)

-- The resultant with f.
res : Poly → R
res p = det (ev p)

res-mul : ∀ p q → res (p *ₚ q) ≡ res p ⊗ res q
res-mul p q = trans (det-cong (ev-* p q)) (det-mul (ev p) (ev q))

res-one : res (const 𝟙) ≡ 𝟙
res-one = trans (det-cong (λ a b → trans (ev-const 𝟙 a b) (*-idˡ _))) (det-identity n)

private
  ev-multiple : ∀ h → ev (h *ₚ monic) ≋ O
  ev-multiple h a b = trans (ev-* h monic a b)
    (trans (∙-cong {A = ev h} {A′ = ev h} (λ _ _ → refl) ev-monic a b) (·-zeroʳ (ev h) a b))

res-reduce : ∀ p h → res (p +ₚ h *ₚ monic) ≡ res p
res-reduce p h = det-cong (λ a b → trans (ev-+ p (h *ₚ monic) a b)
  (trans (cong (λ x → (ev p a b) ⊕ x) (ev-multiple h a b)) (+-idʳ _)))
