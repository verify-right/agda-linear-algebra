{-# OPTIONS --safe --without-K #-}
-- Finite AM–GM over ℕ without division: r^r · ∏ x ≤ (∑ x)^r for x : Fin r → ℕ.
--
-- Proof. The two-point lemma `tangent` says (n+1)·u·vⁿ ≤ uⁿ⁺¹ + n·vⁿ⁺¹, i.e. uⁿ⁺¹ lies above
-- its tangent line at v. Induction on n adds (n+1)·vⁿ·(2uv ≤ u² + v²). For AM–GM put
-- S = ∑ of the last r terms and y the first term; `tangent` at u = r(S+y), v = (r+1)S gives
-- (r+1)^(r+1)·Sʳ·y ≤ rʳ·(S+y)^(r+1), and the induction hypothesis rʳ·∏ ≤ Sʳ finishes.
-- This is the standard tangent-line (Bernoulli) proof; see Hardy, Littlewood and Pólya,
-- *Inequalities*, §2.5.
module Algebra.AMGM where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; NonZero)
open import Data.Nat.Properties
  using (≤-refl; ≤-reflexive; ≤-trans; +-mono-≤; *-monoʳ-≤; *-monoˡ-≤; +-cancelˡ-≤; *-cancelˡ-≤;
         ≤-total; m≤n⇒∃[o]m+o≡n; m^n≢0)
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid public using (sum)
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.*-1-commutativeMonoid public using () renaming (sum to prod)

private
  sq-shift : ∀ u d → 2 * u * (u + d) + d * d ≡ u * u + (u + d) * (u + d)
  sq-shift = solve-∀

  sq-shift′ : ∀ u d → 2 * (u + d) * u + d * d ≡ (u + d) * (u + d) + u * u
  sq-shift′ = solve-∀

  le-plus : ∀ a b → a ≤ a + b
  le-plus = Data.Nat.Properties.m≤m+n

-- 2uv ≤ u² + v².
two-products : ∀ u v → 2 * u * v ≤ u * u + v * v
two-products u v with ≤-total u v
... | inj₁ le with m≤n⇒∃[o]m+o≡n le
...   | d , refl = subst (_≤ u * u + (u + d) * (u + d)) refl
                     (subst (2 * u * (u + d) ≤_) (sq-shift u d) (le-plus _ _))
two-products u v | inj₂ le with m≤n⇒∃[o]m+o≡n le
...   | d , refl = subst (2 * (v + d) * v ≤_) (sq-shift′ v d) (le-plus _ _)

private
  -- a = uⁿ, w = vⁿ.
  step-left : ∀ n u v w → u * (suc n * u * w) + suc n * w * (2 * u * v)
    ≡ (suc n * (u * u) * w + n * u * (v * w)) + suc (suc n) * u * (v * w)
  step-left = solve-∀

  step-right : ∀ n u v a w → u * (u * a + n * (v * w)) + suc n * w * (u * u + v * v)
    ≡ (suc n * (u * u) * w + n * u * (v * w)) + (u * (u * a) + suc n * (v * (v * w)))
  step-right = solve-∀

-- Tangent line: (n+1)·u·vⁿ ≤ uⁿ⁺¹ + n·vⁿ⁺¹.
tangent : ∀ n u v → suc n * u * v ^ n ≤ u ^ suc n + n * v ^ suc n
tangent zero u v = ≤-reflexive (solve-zero u)
  where
  solve-zero : ∀ u → 1 * u * 1 ≡ u * 1 + 0
  solve-zero = solve-∀
tangent (suc n) u v = +-cancelˡ-≤ (suc n * (u * u) * v ^ n + n * u * (v * v ^ n)) _ _
  (subst₂ _≤_ (step-left n u v (v ^ n)) (step-right n u v (u ^ n) (v ^ n))
    (+-mono-≤ (*-monoʳ-≤ u (tangent n u v)) (*-monoʳ-≤ (suc n * v ^ n) (two-products u v))))

private
  -- (r+1)·u = r·v + r(r+1)y for u = r(S+y), v = (r+1)S.
  split : ∀ r S y w → suc r * (r * (S + y)) * w ≡ r * (suc r * S * w) + r * suc r * y * w
  split = solve-∀

  regroup : ∀ r S y w → r * (suc r * S * w) + r * suc r * y * w ≡ r * (suc r * S * w) + r * (suc r * w * y)
  regroup = solve-∀

-- Two-point weighted AM–GM: (r+1)^(r+1)·Sʳ·y ≤ rʳ·(S+y)^(r+1), multiplied by r.
weighted : ∀ r S y → r * (suc r ^ suc r * S ^ r * y) ≤ r * (r ^ r * (S + y) ^ suc r)
weighted r S y = subst₂ _≤_ lhs rhs
  (+-cancelˡ-≤ (r * (suc r * S) ^ suc r) _ _
    (subst₂ _≤_ (trans (split r S y ((suc r * S) ^ r)) (regroup r S y ((suc r * S) ^ r))) (+-comm′ ((r * (S + y)) ^ suc r) (r * (suc r * S) ^ suc r))
      (tangent r (r * (S + y)) (suc r * S))))
  where
  open import Data.Nat.Properties using (+-comm; *-distribʳ-+)
  +-comm′ = +-comm
  lhs : r * (suc r * (suc r * S) ^ r * y) ≡ r * (suc r ^ suc r * S ^ r * y)
  lhs = cong (r *_) (cong (_* y) (trans (cong (suc r *_) (powˡ (suc r) S r)) (sym (assoc′ (suc r) (suc r ^ r) (S ^ r)))))
    where
    open import Data.Nat.Properties using (*-assoc)
    assoc′ = *-assoc
    powˡ : ∀ a b n → (a * b) ^ n ≡ a ^ n * b ^ n
    powˡ a b n = Data.Nat.Properties.^-distribʳ-* n a b
      where import Data.Nat.Properties
  rhs : (r * (S + y)) ^ suc r ≡ r * (r ^ r * (S + y) ^ suc r)
  rhs = trans (Data.Nat.Properties.^-distribʳ-* (suc r) r (S + y)) (Data.Nat.Properties.*-assoc r (r ^ r) _)
    where import Data.Nat.Properties

private
  reorder : ∀ c y P e → c * y * (e * P) ≡ e * (c * (y * P))
  reorder = solve-∀
  reorder′ : ∀ c s y → c * y * s ≡ c * s * y
  reorder′ = solve-∀

amgm : ∀ r (x : Fin r → ℕ) → r ^ r * prod x ≤ sum x ^ r
amgm zero x = ≤-refl
amgm (suc zero) x = ≤-reflexive (one (x zero))
  where
  one : ∀ y → 1 * (y * 1) ≡ (y + 0) * 1
  one = solve-∀
amgm (suc r@(suc k)) x = *-cancelˡ-≤ (r ^ r) {{pow-nz}}
  (subst₂ _≤_ (reorder (suc r ^ suc r) y P (r ^ r)) (cong (r ^ r *_) (cong (_^ suc r) (+-comm S y)))
    (≤-trans (*-monoʳ-≤ (suc r ^ suc r * y) (amgm r t)) B))
  where
  open import Data.Nat.Properties using (+-comm)
  y = x zero
  t = λ i → x (suc i)
  S = sum t
  P = prod t
  pow-nz : NonZero (r ^ r)
  pow-nz = m^n≢0 r r
  B : suc r ^ suc r * y * S ^ r ≤ r ^ r * (S + y) ^ suc r
  B = subst (_≤ r ^ r * (S + y) ^ suc r) (sym (reorder′ (suc r ^ suc r) (S ^ r) y))
        (*-cancelˡ-≤ r (weighted r S y))
