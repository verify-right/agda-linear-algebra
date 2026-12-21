{-# OPTIONS --safe --without-K #-}
-- √5 is irrational, constructively: x² = 5y² in ℕ forces x = y = 0.
--
-- Proof by strong induction on x. If x² = 5y², then 5 ∣ x², so 5 ∣ x by
-- Euclid's lemma (5 is prime): x = 5x′. Then y² = 5x′², hence y = 5y′ and
-- x′² = 5y′². If x′ > 0 then x′ < x, so the induction hypothesis gives
-- x′ = 0, a contradiction; hence x′ = 0 and x = 0, then y² = 0.
-- `norm-zero` transfers this to the golden norm: u² + uv − v² = 0 in ℤ
-- forces u = v = 0, since 4(u² + uv − v²) = (2u + v)² − 5v².
-- Reference: G. H. Hardy and E. M. Wright, An Introduction to the Theory of
--   Numbers, 6th ed., Oxford, 2008, §4.3 (irrationality of √5 by descent).
module Integer.SqrtFive where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _*_; _+_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Primality using (Prime; prime?; euclidsLemma)
open import Data.Nat.Induction using (<-rec)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; sym; trans)

private
  five-prime : Prime 5
  five-prime = from-yes (prime? 5)

  -- 5 ∣ m·m ⇒ m = m′·5.
  root : ∀ m → 5 ∣ m * m → Σ ℕ λ m′ → m ≡ m′ * 5
  root m h with euclidsLemma m m five-prime h
  ... | inj₁ (divides m′ e) = m′ , e
  ... | inj₂ (divides m′ e) = m′ , e

  sq-div : ∀ x y → x * x ≡ 5 * (y * y) → 5 ∣ x * x
  sq-div x y e = divides (y * y) (trans e (NP.*-comm 5 (y * y)))

  five-sq : ∀ a → (a * 5) * (a * 5) ≡ 5 * (5 * (a * a))
  five-sq = solve-∀

  lt5 : ∀ n → suc n < suc n * 5
  lt5 n = P.subst (suc (suc n) ℕ.≤_) (sym (split n)) (NP.m≤m+n (suc (suc n)) (n * 4 + 3))
    where split : ∀ n → suc n * 5 ≡ suc (suc n) + (n * 4 + 3)
          split = solve-∀

sq5 : ∀ x y → x * x ≡ 5 * (y * y) → x ≡ 0
sq5 = <-rec (λ x → ∀ y → x * x ≡ 5 * (y * y) → x ≡ 0) step
  where
  step : ∀ x → (∀ {x′} → x′ < x → ∀ y → x′ * x′ ≡ 5 * (y * y) → x′ ≡ 0) → ∀ y → x * x ≡ 5 * (y * y) → x ≡ 0
  step x ih y e with root x (sq-div x y e)
  ... | x′ , refl = part x′ ih y e
    where
    part : ∀ x′ → (∀ {x″} → x″ < x′ * 5 → ∀ y → x″ * x″ ≡ 5 * (y * y) → x″ ≡ 0) →
           ∀ y → (x′ * 5) * (x′ * 5) ≡ 5 * (y * y) → x′ * 5 ≡ 0
    part zero ih y e = refl
    part (suc z) ih y e = after (root y (divides (suc z * suc z) (trans (sym e1) (NP.*-comm 5 (suc z * suc z)))))
      where
      e1 : 5 * (suc z * suc z) ≡ y * y
      e1 = NP.*-cancelˡ-≡ (5 * (suc z * suc z)) (y * y) 5 (trans (sym (five-sq (suc z))) e)
      after : Σ ℕ (λ y′ → y ≡ y′ * 5) → suc z * 5 ≡ 0
      after (y′ , refl) = ⊥-elim (NP.1+n≢0 (ih (lt5 z) y′ (NP.*-cancelˡ-≡ (suc z * suc z) (5 * (y′ * y′)) 5 (trans e1 (five-sq y′)))))

-- Zero of the golden norm.
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver as ZS using ()

private
  four-norm : ∀ u v → + 4 ℤ.* (u ℤ.* u ℤ.+ u ℤ.* v ℤ.- v ℤ.* v) ≡ (+ 2 ℤ.* u ℤ.+ v) ℤ.* (+ 2 ℤ.* u ℤ.+ v) ℤ.- + 5 ℤ.* (v ℤ.* v)
  four-norm = ZS.solve-∀

-- Integer form: x² = 5y² gives x = 0 and y = 0.
int-sqrt5 : ∀ x y → x ℤ.* x ≡ + 5 ℤ.* (y ℤ.* y) → x ≡ + 0 × y ≡ + 0
int-sqrt5 x y e = zero-abs x x0 , zero-abs y y0
  where
  e′ : ∣ x ∣ * ∣ x ∣ ≡ 5 * (∣ y ∣ * ∣ y ∣)
  e′ = trans (sym (ZP.abs-* x x)) (trans (cong ∣_∣ e) (trans (ZP.abs-* (+ 5) (y ℤ.* y)) (cong (5 *_) (ZP.abs-* y y))))
  x0 : ∣ x ∣ ≡ 0
  x0 = sq5 ∣ x ∣ ∣ y ∣ e′
  zero-abs : ∀ m → ∣ m ∣ ≡ 0 → m ≡ + 0
  zero-abs (+ .0) refl = refl
  yy : 5 * (∣ y ∣ * ∣ y ∣) ≡ 0
  yy = trans (sym e′) (cong (λ t → t * t) x0)
  y0 : ∣ y ∣ ≡ 0
  y0 with NP.m*n≡0⇒m≡0∨n≡0 5 yy
  ... | inj₂ h with NP.m*n≡0⇒m≡0∨n≡0 ∣ y ∣ h
  ...   | inj₁ z = z
  ...   | inj₂ z = z

-- u² + uv − v² = 0 forces u = v = 0.
norm-zero : ∀ u v → u ℤ.* u ℤ.+ u ℤ.* v ℤ.- v ℤ.* v ≡ + 0 → u ≡ + 0 × v ≡ + 0
norm-zero u v n0 = u0 , v0
  where
  x = + 2 ℤ.* u ℤ.+ v

  eq : x ℤ.* x ≡ + 5 ℤ.* (v ℤ.* v)
  eq = ZP.i-j≡0⇒i≡j (x ℤ.* x) (+ 5 ℤ.* (v ℤ.* v))
    (trans (sym (four-norm u v)) (cong (+ 4 ℤ.*_) n0))

  zeros : x ≡ + 0 × v ≡ + 0
  zeros = int-sqrt5 x v eq

  v0 : v ≡ + 0
  v0 = proj₂ zeros

  u0 : u ≡ + 0
  u0 = ZP.*-cancelˡ-≡ (+ 2) u (+ 0) (trans (sym (ZP.+-identityʳ (+ 2 ℤ.* u)))
    (trans (cong (λ t → + 2 ℤ.* u ℤ.+ t) (sym v0)) (proj₁ zeros)))
