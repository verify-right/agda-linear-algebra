{-# OPTIONS --safe --without-K #-}
-- Valuations of ℤ[√d] at an inert prime p, and the p-part of the norm identity.
--
-- Let p = base q be a prime such that d is not a square mod p (`nr`). Then p is inert in ℤ[√d]: 𝔭 = (p) is
-- prime, N𝔭 = p², and 𝔭ʲ = (pʲ). The valuation v_𝔭(a) of a = x + y√d ≠ 0 is the largest k with pᵏ ∣ x and pᵏ ∣ y.
--   `inert-valuation`:  for a with nonzero norm there is k with  v_p(N a) = k + k  (that is v_p(N a) = 2·v_𝔭(a),
--                       N𝔭^{v_𝔭(a)} = p^{v_p(N a)}) and, for every j,  (pʲ ∣ x and pʲ ∣ y) ⟺ j ≤ k.
-- Proof. If p ∣ x² − d·y² then p ∣ y: otherwise t·y ≡ 1 (mod p) (Bézout) and (t·x)² − d is divisible by p,
-- contradicting `nr`; hence p ∣ x as well (`both-divide`). Write x = x′·pʲ, y = y′·pʲ, so N a = (x′² − d·y′²)·p²ʲ.
-- If p²ʲ⁺¹ ∣ N a then p ∣ x′² − d·y′², so p ∣ x′, p ∣ y′ and p²ʲ⁺² ∣ N a (`descent`, `odd-impossible`). So
-- v_p(N a) is even, and p²ʲ ∣ N a ⟹ pʲ ∣ x, y by induction on j.
-- Reference: Neukirch, Algebraic Number Theory, Ch. I, Prop. 8.3 (inert primes: f = 2, e = g = 1).
module Arithmetic.QuadraticInertPrime where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility as ND using (_∣?_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; -_) renaming (∣_∣ to ∣_∣ᶻ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans; ∣m∣n⇒∣m+n; ∣n⇒∣m*n; ∣m⇒∣m*n; ∣⇒∣ᵤ; ∣ᵤ⇒∣; *-cancelʳ-∣)
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_; yes; no)
open import Data.Nat.Primality using (Prime; euclidsLemma; prime⇒irreducible)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; norm; Regular; w)
open import Arithmetic.QuadraticSplitPrime using (pw; module Local)
open import Integer.Bezout using (bezout; bezout-of)
open Z[√_] using (re; im)

module Inert {d : ℤ} {q : ℕ} (pp : Prime (base q)) (nr : ∀ x → ¬ (+ base q ∣ x * x - d)) where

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

  ----------------------------------------------------------------------
  -- p ∣ x² − d y² forces p ∣ x and p ∣ y

  sq-prime : ∀ x → P₀ ∣ x * x → P₀ ∣ x
  sq-prime x h with euclidsLemma ∣ x ∣ᶻ ∣ x ∣ᶻ pp (P.subst (base q ND.∣_) (ZP.∣i*j∣≡∣i∣*∣j∣ x x) (∣⇒∣ᵤ h))
  ... | inj₁ y = ∣ᵤ⇒∣ y
  ... | inj₂ y = ∣ᵤ⇒∣ y

  -- An inverse of y modulo p.
  inv : ∀ y → ¬ (P₀ ∣ y) → Σ ℤ (λ t → P₀ ∣ t * y - + 1)
  inv y np with bezout-of P₀ y
  ... | bezout g a′ b′ s t a≡ b≡ u
    with prime⇒irreducible pp {g} (ND.divides ∣ a′ ∣ᶻ (P.trans (P.cong ∣_∣ᶻ a≡)
           (P.trans (ZP.∣i*j∣≡∣i∣*∣j∣ (+ g) a′) (NP.*-comm g ∣ a′ ∣ᶻ))))
  ...   | inj₁ refl = t , divides (- s) (P.trans (P.cong (λ z → t * z - + 1) b≡′)
            (P.trans (go s t a′ b′ u) (P.cong (λ z → (- s) * z) (P.sym a≡′))))
    where
    a≡′ : P₀ ≡ a′
    a≡′ = P.trans a≡ (ZP.*-identityˡ a′)
    b≡′ : y ≡ b′
    b≡′ = P.trans b≡ (ZP.*-identityˡ b′)
    go : ∀ s t A B → s * A + t * B ≡ + 1 → t * B - + 1 ≡ (- s) * A
    go s t A B u = P.trans (P.cong (λ z → t * B - z) (P.sym u)) (alg s t A B)
      where alg : ∀ s t A B → t * B - (s * A + t * B) ≡ (- s) * A
            alg = solve-∀
  ...   | inj₂ refl = ⊥-elim (np (divides b′ (P.trans b≡ (ZP.*-comm P₀ b′))))

  both-divide : ∀ x y → P₀ ∣ x * x - d * (y * y) → P₀ ∣ x × P₀ ∣ y
  both-divide x y h with base q ∣? ∣ y ∣ᶻ
  ... | yes dy = go (∣ᵤ⇒∣ dy)
    where
    go : P₀ ∣ y → P₀ ∣ x × P₀ ∣ y
    go py = sq-prime x (P.subst (P₀ ∣_) (back (x * x) (d * (y * y)))
            (∣m∣n⇒∣m+n h (∣n⇒∣m*n d (∣m⇒∣m*n y py)))) , py
      where back : ∀ a b → (a - b) + b ≡ a
            back = solve-∀
  ... | no ndy with inv y (λ e → ndy (∣⇒∣ᵤ e))
  ...   | t , ht = ⊥-elim (nr (t * x) (P.subst (P₀ ∣_) (alg t x y d)
            (∣m∣n⇒∣m+n (∣n⇒∣m*n (t * t) h) (∣n⇒∣m*n d (∣m⇒∣m*n (t * y + + 1) ht)))))
    where alg : ∀ t x y d → (t * t) * (x * x - d * (y * y)) + d * ((t * y - + 1) * (t * y + + 1)) ≡ (t * x) * (t * x) - d
          alg = solve-∀

  ----------------------------------------------------------------------
  -- Descent

  module _ (a : Z[√ d ]) where

    private
      x y : ℤ
      x = re a
      y = im a

    norm-scaled : ∀ m x′ y′ → x ≡ x′ * m → y ≡ y′ * m → norm a ≡ (x′ * x′ - d * (y′ * y′)) * (m * m)
    norm-scaled m x′ y′ ex ey = P.trans (P.cong₂ (λ u v → u * u - d * (v * v)) ex ey) (go d m x′ y′)
      where go : ∀ d m p q → (p * m) * (p * m) - d * ((q * m) * (q * m)) ≡ (p * p - d * (q * q)) * (m * m)
            go = solve-∀

    -- pʲ ∣ x, y ⟹ p²ʲ ∣ N a.
    content-norm : ∀ j → pw q j ∣ x → pw q j ∣ y → pw q (j ℕ.+ j) ∣ norm a
    content-norm j (divides x′ ex) (divides y′ ey) =
      divides (x′ * x′ - d * (y′ * y′)) (P.trans (norm-scaled (pw q j) x′ y′ ex ey)
        (P.cong (λ z → (x′ * x′ - d * (y′ * y′)) * z) (P.sym (pw-add j j))))

    -- p²ʲ⁺¹ ∣ N a and x = x′pʲ, y = y′pʲ imply p ∣ x′, p ∣ y′.
    descent₁ : ∀ j x′ y′ → x ≡ x′ * pw q j → y ≡ y′ * pw q j → pw q (suc (j ℕ.+ j)) ∣ norm a →
      P₀ ∣ x′ × P₀ ∣ y′
    descent₁ j x′ y′ ex ey (divides c eq) = both-divide x′ y′ (*-cancelʳ-∣ (pw q j * pw q j) {{nzpp j}} cancelled)
      where
      nzpp : ∀ j → ℤ.NonZero (pw q j * pw q j)
      nzpp j = ZP.i*j≢0 (pw q j) (pw q j) {{nzp j}} {{nzp j}}
      cancelled : (P₀ * (pw q j * pw q j)) ∣ ((x′ * x′ - d * (y′ * y′)) * (pw q j * pw q j))
      cancelled = P.subst₂ _∣_ (P.trans (pw-suc (j ℕ.+ j)) (P.cong (P₀ *_) (pw-add j j)))
        (norm-scaled (pw q j) x′ y′ ex ey) (divides c eq)

    -- One more factor p in both coordinates.
    lift : ∀ j x′ y′ → x ≡ x′ * pw q j → y ≡ y′ * pw q j → P₀ ∣ x′ → P₀ ∣ y′ → pw q (suc j) ∣ x × pw q (suc j) ∣ y
    lift j x′ y′ ex ey (divides u eu) (divides v ev) =
      divides u (P.trans ex (P.trans (P.cong (_* pw q j) eu) (P.trans (sh u P₀ (pw q j)) (P.cong (u *_) (P.sym (pw-suc j))))))
      , divides v (P.trans ey (P.trans (P.cong (_* pw q j) ev) (P.trans (sh v P₀ (pw q j)) (P.cong (v *_) (P.sym (pw-suc j))))))
      where sh : ∀ u p m → (u * p) * m ≡ u * (p * m)
            sh = solve-∀

    -- p²ʲ ∣ N a ⟹ pʲ ∣ x and pʲ ∣ y.
    descent : ∀ j → pw q (j ℕ.+ j) ∣ norm a → pw q j ∣ x × pw q j ∣ y
    descent zero _ = divides x (P.sym (ZP.*-identityʳ x)) , divides y (P.sym (ZP.*-identityʳ y))
    descent (suc j) h = step (descent j h0)
      where
      h2 : pw q (suc (suc (j ℕ.+ j))) ∣ norm a
      h2 = P.subst (λ n → pw q n ∣ norm a) (P.cong suc (NP.+-suc j j)) h
      h0 : pw q (j ℕ.+ j) ∣ norm a
      h0 = ∣-trans (pw-mono {j ℕ.+ j} {suc (suc (j ℕ.+ j))} (NP.≤-trans (NP.n≤1+n _) (NP.n≤1+n _))) h2
      h1 : pw q (suc (j ℕ.+ j)) ∣ norm a
      h1 = ∣-trans (pw-mono {suc (j ℕ.+ j)} {suc (suc (j ℕ.+ j))} (NP.n≤1+n _)) h2
      step : pw q j ∣ x × pw q j ∣ y → pw q (suc j) ∣ x × pw q (suc j) ∣ y
      step (divides x′ ex , divides y′ ey) =
        go (descent₁ j x′ y′ ex ey h1)
        where
        go : P₀ ∣ x′ × P₀ ∣ y′ → pw q (suc j) ∣ x × pw q (suc j) ∣ y
        go (dx , dy) = lift j x′ y′ ex ey dx dy

    -- p²ʲ⁺¹ ∣ N a ⟹ p²ʲ⁺² ∣ N a.
    odd-even : ∀ j → pw q (suc (j ℕ.+ j)) ∣ norm a → pw q (suc j ℕ.+ suc j) ∣ norm a
    odd-even j h with descent j (∣-trans (pw-mono {j ℕ.+ j} {suc (j ℕ.+ j)} (NP.n≤1+n _)) h)
    ... | divides x′ ex , divides y′ ey with descent₁ j x′ y′ ex ey h
    ...   | dx , dy with lift j x′ y′ ex ey dx dy
    ...     | cx , cy = content-norm (suc j) cx cy

  ----------------------------------------------------------------------
  -- The valuation

  parity : ∀ m → Σ ℕ (λ k → m ≡ k ℕ.+ k ⊎ m ≡ suc (k ℕ.+ k))
  parity zero = zero , inj₁ refl
  parity (suc m) with parity m
  ... | k , inj₂ e = suc k , inj₁ (P.trans (P.cong suc e) (P.cong suc (P.sym (NP.+-suc k k))))
  ... | k , inj₁ e = k , inj₂ (P.cong suc e)

  half : ∀ {j k} → j ℕ.+ j ≤ k ℕ.+ k → j ≤ k
  half {j} {k} le = NP.≮⇒≥ (λ lt → NP.<-irrefl refl
    (NP.<-≤-trans (NP.+-mono-< (NP.n<1+n k) (NP.n<1+n k)) (NP.≤-trans (NP.+-mono-≤ lt lt) le)))

  inert-valuation : ∀ (a : Z[√ d ]) (r : Regular a) →
    Σ ℕ (λ k → w q a r ≡ k ℕ.+ k × ∀ j → (pw q j ∣ re a × pw q j ∣ im a) ⇔ j ≤ k)
  inert-valuation a r with parity (w q a r)
  ... | k , inj₂ e = ⊥-elim (NP.1+n≰n {suc (k ℕ.+ k)}
    (NP.≤-trans (NP.≤-reflexive (P.sym (P.cong suc (NP.+-suc k k))))
      (P.subst (suc k ℕ.+ suc k ≤_) e (dvd≤ (norm a) {{nzN}} (suc k ℕ.+ suc k)
        (odd-even a k (≤dvd (norm a) {{nzN}} (suc (k ℕ.+ k)) (NP.≤-reflexive (P.sym e))))))))
    where nzN : NonZero ∣ norm a ∣ᶻ
          nzN = ℕ.>-nonZero (NP.n≢0⇒n>0 r)
  ... | k , inj₁ e = k , e , λ j → mk⇔ (fwd j) (bwd j)
    where
    nzN : NonZero ∣ norm a ∣ᶻ
    nzN = ℕ.>-nonZero (NP.n≢0⇒n>0 r)
    fwd : ∀ j → pw q j ∣ re a × pw q j ∣ im a → j ≤ k
    fwd j (dx , dy) = half (P.subst (j ℕ.+ j ≤_) e (dvd≤ (norm a) {{nzN}} (j ℕ.+ j) (content-norm a j dx dy)))
    bwd : ∀ j → j ≤ k → pw q j ∣ re a × pw q j ∣ im a
    bwd j jk = descent a j (≤dvd (norm a) {{nzN}} (j ℕ.+ j)
      (NP.≤-trans (NP.+-mono-≤ jk jk) (NP.≤-reflexive (P.sym e))))
