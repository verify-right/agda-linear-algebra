{-# OPTIONS --safe --without-K #-}
-- Valuation of ℤ[√d] at a ramified prime p, with membership in the powers of 𝔭.
--
-- Let p = base q be a prime with d = u·p and p ∤ u (p exactly divides d; p = 2 is allowed). Then 𝔭 = (p, √d) satisfies
-- 𝔭² = (p), and a = x + y√d lies in
--   𝔭²ⁱ   iff  pⁱ ∣ x and pⁱ ∣ y,
--   𝔭²ⁱ⁺¹ iff  pⁱ⁺¹ ∣ x and pⁱ ∣ y.
-- `ram-even`, `ram-odd`: for a with nonzero norm, a ∈ 𝔭ʲ ⟺ j ≤ v_p(|N a|). So v_𝔭(a) = v_p(|N a|) and N𝔭 = p.
-- Proof: write x = x′pⁱ, y = y′pⁱ. Then N a = (x′² − d·y′²)·p²ⁱ, and p ∣ d gives p²ⁱ⁺¹ ∣ N a ⟹ p ∣ x′.
-- With x = x′pⁱ⁺¹, y = y′pⁱ and d = u·p: N a = p²ⁱ⁺¹·(x′²p − u·y′²), so p²ⁱ⁺² ∣ N a ⟹ p ∣ u·y′² ⟹ p ∣ y′ (p ∤ u).
-- The two steps alternate in an induction on i.
-- Reference: Neukirch, Algebraic Number Theory, Ch. I, Prop. 8.3 (ramified primes: e = 2, f = g = 1).
module Arithmetic.QuadraticRamifiedPrime where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility as ND using ()
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; -_) renaming (∣_∣ to ∣_∣ᶻ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans; ∣m∣n⇒∣m-n; ∣n⇒∣m*n; ∣⇒∣ᵤ; ∣ᵤ⇒∣; *-cancelʳ-∣)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; norm; Regular; w)
open import Arithmetic.QuadraticSplitPrime using (pw; module Local)
open Z[√_] using (re; im)

module Ramified {d : ℤ} {q : ℕ} (pp : Prime (base q)) (u : ℤ) (du : d ≡ u * + base q) (nu : ¬ (+ base q ∣ u)) where

  open Local q using (pw-mono; dvd≤; ≤dvd)

  P₀ : ℤ
  P₀ = + base q

  private
    nzp : ∀ j → NonZero (base q ^ j)
    nzp j = NP.m^n≢0 (base q) j

    instance
      nzb : NonZero (base q)
      nzb = _

  pw-suc : ∀ j → pw q (suc j) ≡ P₀ * pw q j
  pw-suc j = ZP.pos-* (base q) (base q ^ j)

  pw-add : ∀ j k → pw q (j ℕ.+ k) ≡ pw q j * pw q k
  pw-add j k = P.trans (P.cong +_ (NP.^-distribˡ-+-* (base q) j k)) (ZP.pos-* (base q ^ j) (base q ^ k))

  prime-mul : ∀ a b → P₀ ∣ a * b → P₀ ∣ a ⊎ P₀ ∣ b
  prime-mul a b h with euclidsLemma ∣ a ∣ᶻ ∣ b ∣ᶻ pp (P.subst (base q ND.∣_) (ZP.∣i*j∣≡∣i∣*∣j∣ a b) (∣⇒∣ᵤ h))
  ... | inj₁ y = inj₁ (∣ᵤ⇒∣ y)
  ... | inj₂ y = inj₂ (∣ᵤ⇒∣ y)

  cancel-P : ∀ (K r N Q : ℤ) .{{_ : ℤ.NonZero K}} → N ≡ r * K → Q ≡ P₀ * K → Q ∣ N → P₀ ∣ r
  cancel-P K r N Q eN eQ h = *-cancelʳ-∣ K (P.subst₂ _∣_ eQ eN h)

  sq-prime : ∀ x → P₀ ∣ x * x → P₀ ∣ x
  sq-prime x h with prime-mul x x h
  ... | inj₁ y = y
  ... | inj₂ y = y

  module _ (a : Z[√ d ]) where

    private
      x y : ℤ
      x = re a
      y = im a

      nzM : ∀ j → ℤ.NonZero (pw q j * pw q j)
      nzM j = ZP.i*j≢0 (pw q j) (pw q j) {{nzp j}} {{nzp j}}

      nzPM : ∀ j → ℤ.NonZero (P₀ * (pw q j * pw q j))
      nzPM j = ZP.i*j≢0 P₀ (pw q j * pw q j) {{nzb}} {{nzM j}}

    E O : ℕ → Set
    E i = pw q i ∣ x × pw q i ∣ y
    O i = pw q (suc i) ∣ x × pw q i ∣ y

    norm-even : ∀ m x′ y′ → x ≡ x′ * m → y ≡ y′ * m → norm a ≡ (x′ * x′ - d * (y′ * y′)) * (m * m)
    norm-even m x′ y′ ex ey = P.trans (P.cong₂ (λ s t → s * s - d * (t * t)) ex ey) (go d m x′ y′)
      where go : ∀ d m p q → (p * m) * (p * m) - d * ((q * m) * (q * m)) ≡ (p * p - d * (q * q)) * (m * m)
            go = solve-∀

    norm-odd : ∀ m x′ y′ → x ≡ x′ * (P₀ * m) → y ≡ y′ * m →
      norm a ≡ ((x′ * x′) * P₀ - u * (y′ * y′)) * (P₀ * (m * m))
    norm-odd m x′ y′ ex ey = P.trans (P.cong₂ (λ s t → s * s - d * (t * t)) ex ey)
      (P.trans (P.cong (λ z → (x′ * (P₀ * m)) * (x′ * (P₀ * m)) - z * ((y′ * m) * (y′ * m))) du) (go u P₀ m x′ y′))
      where go : ∀ u P m p q → (p * (P * m)) * (p * (P * m)) - (u * P) * ((q * m) * (q * m))
                 ≡ ((p * p) * P - u * (q * q)) * (P * (m * m))
            go = solve-∀

    even⇒norm : ∀ i → E i → pw q (i ℕ.+ i) ∣ norm a
    even⇒norm i (divides x′ ex , divides y′ ey) = divides (x′ * x′ - d * (y′ * y′))
      (P.trans (norm-even (pw q i) x′ y′ ex ey) (P.cong ((x′ * x′ - d * (y′ * y′)) *_) (P.sym (pw-add i i))))

    odd⇒norm : ∀ i → O i → pw q (suc (i ℕ.+ i)) ∣ norm a
    odd⇒norm i (divides x′ ex , divides y′ ey) = divides ((x′ * x′) * P₀ - u * (y′ * y′))
      (P.trans (norm-odd (pw q i) x′ y′ (P.trans ex (P.cong (x′ *_) (pw-suc i))) ey)
        (P.cong (((x′ * x′) * P₀ - u * (y′ * y′)) *_) (P.sym (P.trans (pw-suc (i ℕ.+ i)) (P.cong (P₀ *_) (pw-add i i))))))

    stepE : ∀ i x′ y′ → x ≡ x′ * pw q i → y ≡ y′ * pw q i → pw q (suc (i ℕ.+ i)) ∣ norm a → P₀ ∣ x′
    stepE i x′ y′ ex ey (divides c eq) = sq-prime x′ (P.subst (P₀ ∣_) (back (x′ * x′) (d * (y′ * y′)))
        (Data.Integer.Divisibility.Signed.∣m∣n⇒∣m+n hr (divides (u * (y′ * y′)) dd)))
      where
      hr : P₀ ∣ x′ * x′ - d * (y′ * y′)
      hr = cancel-P (pw q i * pw q i) _ (norm a) (pw q (suc (i ℕ.+ i))) {{nzM i}}
        (norm-even (pw q i) x′ y′ ex ey) (P.trans (pw-suc (i ℕ.+ i)) (P.cong (P₀ *_) (pw-add i i))) (divides c eq)
      dd : d * (y′ * y′) ≡ (u * (y′ * y′)) * P₀
      dd = P.trans (P.cong (λ z → z * (y′ * y′)) du) (sh u P₀ (y′ * y′))
        where sh : ∀ u P v → (u * P) * v ≡ (u * v) * P
              sh = solve-∀
      back : ∀ a b → (a - b) + b ≡ a
      back = solve-∀

    finishO : ∀ y′ → P₀ ∣ u * (y′ * y′) → P₀ ∣ y′
    finishO y′ h with prime-mul u (y′ * y′) h
    ... | inj₁ h′ = ⊥-elim (nu h′)
    ... | inj₂ h′ = sq-prime y′ h′

    stepO : ∀ i x′ y′ → x ≡ x′ * pw q (suc i) → y ≡ y′ * pw q i → pw q (suc (suc (i ℕ.+ i))) ∣ norm a → P₀ ∣ y′
    stepO i x′ y′ ex ey (divides c eq) = finishO y′ rest
      where
      ex′ : x ≡ x′ * (P₀ * pw q i)
      ex′ = P.trans ex (P.cong (x′ *_) (pw-suc i))
      eQ : pw q (suc (suc (i ℕ.+ i))) ≡ P₀ * (P₀ * (pw q i * pw q i))
      eQ = P.trans (pw-suc (suc (i ℕ.+ i))) (P.cong (P₀ *_) (P.trans (pw-suc (i ℕ.+ i)) (P.cong (P₀ *_) (pw-add i i))))
      hr : P₀ ∣ (x′ * x′) * P₀ - u * (y′ * y′)
      hr = cancel-P (P₀ * (pw q i * pw q i)) ((x′ * x′) * P₀ - u * (y′ * y′)) (norm a)
             (pw q (suc (suc (i ℕ.+ i)))) {{nzPM i}} (norm-odd (pw q i) x′ y′ ex′ ey) eQ (divides c eq)
      h1 : P₀ ∣ (x′ * x′) * P₀
      h1 = divides (x′ * x′) refl
      sub2 : ∀ A B → A - (A - B) ≡ B
      sub2 = solve-∀
      rest : P₀ ∣ u * (y′ * y′)
      rest = P.subst (P₀ ∣_) (sub2 ((x′ * x′) * P₀) (u * (y′ * y′))) (∣m∣n⇒∣m-n h1 hr)

    liftE : ∀ i x′ y′ → x ≡ x′ * pw q i → y ≡ y′ * pw q i → P₀ ∣ x′ → pw q (suc i) ∣ x × pw q i ∣ y
    liftE i x′ y′ ex ey (divides x″ ex′) =
      divides x″ (P.trans ex (P.trans (P.cong (λ z → z * pw q i) ex′) (P.trans (sh x″ P₀ (pw q i)) (P.cong (x″ *_) (P.sym (pw-suc i))))))
      , divides y′ ey
      where sh : ∀ u p m → (u * p) * m ≡ u * (p * m)
            sh = solve-∀

    liftO : ∀ i y′ → y ≡ y′ * pw q i → P₀ ∣ y′ → pw q (suc i) ∣ y
    liftO i y′ ey (divides y″ ey′) =
      divides y″ (P.trans ey (P.trans (P.cong (λ z → z * pw q i) ey′) (P.trans (sh y″ P₀ (pw q i)) (P.cong (y″ *_) (P.sym (pw-suc i))))))
      where sh : ∀ u p m → (u * p) * m ≡ u * (p * m)
            sh = solve-∀

    mutual
      descent-even : ∀ i → pw q (i ℕ.+ i) ∣ norm a → E i
      descent-even zero _ = divides x (P.sym (ZP.*-identityʳ x)) , divides y (P.sym (ZP.*-identityʳ y))
      descent-even (suc i) h = step (descent-odd i h1)
        where
        h2 : pw q (suc (suc (i ℕ.+ i))) ∣ norm a
        h2 = P.subst (λ n → pw q n ∣ norm a) (P.cong suc (NP.+-suc i i)) h
        h1 : pw q (suc (i ℕ.+ i)) ∣ norm a
        h1 = ∣-trans (pw-mono {suc (i ℕ.+ i)} {suc (suc (i ℕ.+ i))} (NP.n≤1+n _)) h2
        step : O i → E (suc i)
        step (dx , divides y′ ey) with dx
        ... | divides x′ ex = dx , liftO i y′ ey (stepO i x′ y′ ex ey h2)

      descent-odd : ∀ i → pw q (suc (i ℕ.+ i)) ∣ norm a → O i
      descent-odd i h = step (descent-even i (∣-trans (pw-mono {i ℕ.+ i} {suc (i ℕ.+ i)} (NP.n≤1+n _)) h))
        where
        step : E i → O i
        step (divides x′ ex , divides y′ ey) = liftE i x′ y′ ex ey (stepE i x′ y′ ex ey h)

    -- a ∈ 𝔭²ⁱ ⟺ 2i ≤ v_p(|N a|).
    ram-even : ∀ (r : Regular a) i → E i ⇔ i ℕ.+ i ≤ w q a r
    ram-even r i = mk⇔ (λ e → dvd≤ (norm a) {{nzN r}} (i ℕ.+ i) (even⇒norm i e))
      (λ le → descent-even i (≤dvd (norm a) {{nzN r}} (i ℕ.+ i) le))
      where nzN : Regular a → NonZero ∣ norm a ∣ᶻ
            nzN r = ℕ.>-nonZero (NP.n≢0⇒n>0 r)

    -- a ∈ 𝔭²ⁱ⁺¹ ⟺ 2i + 1 ≤ v_p(|N a|).
    ram-odd : ∀ (r : Regular a) i → O i ⇔ suc (i ℕ.+ i) ≤ w q a r
    ram-odd r i = mk⇔ (λ e → dvd≤ (norm a) {{nzN r}} (suc (i ℕ.+ i)) (odd⇒norm i e))
      (λ le → descent-odd i (≤dvd (norm a) {{nzN r}} (suc (i ℕ.+ i)) le))
      where nzN : Regular a → NonZero ∣ norm a ∣ᶻ
            nzN r = ℕ.>-nonZero (NP.n≢0⇒n>0 r)
