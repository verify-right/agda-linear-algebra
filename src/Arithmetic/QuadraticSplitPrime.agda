{-# OPTIONS --safe --without-K #-}
-- Valuations of ℤ[√d] at the two primes above a split prime p, and the product formula for the norm.
--
-- Let p = base q be a prime. A `Root` is a p-adic square root of d, given by integers ρₖ with
-- ρₖ² ≡ d (mod pᵏ) and ρₖ₊₁ ≡ ρₖ (mod pᵏ). It determines the prime 𝔭 = (p, √d − ρ₁) of ℤ[√d]:
-- 𝔭ᵏ = (pᵏ, √d − ρₖ), so x + y√d ∈ 𝔭ᵏ iff pᵏ ∣ x + y·ρₖ. The conjugate root −ρ gives the other prime 𝔭′.
-- For a with nonzero norm, `v` is the exponent of 𝔭 in (a):
--   `v-char`:       a ∈ 𝔭ᵏ  ⟺  k ≤ v(a);
--   `split-product`: v_𝔭(a) + v_𝔭′(a) = v_p(N a), that is  N𝔭^{v_𝔭(a)} · N𝔭′^{v_𝔭′(a)} = p^{v_p(N a)}  (N𝔭 = N𝔭′ = p).
-- Proof of `split-product`: put m = v_p(N a), K = m + 1, u = x + yρ_K and u′ = x − yρ_K. Then N a = u·u′ + y²(ρ_K² − d)
-- and pᴷ divides the last term, so v_p(u·u′) = m, and v_p is additive on products. Also v(a) = v_p(u) since
-- ρ_K ≡ ρₖ (mod pᵏ) for k ≤ K.
-- Reference: Neukirch, Algebraic Number Theory, Ch. I, Prop. 8.3 and Ch. I §8, formula N(𝔞) = ∏ N𝔭^{v_𝔭(a)}.
module Arithmetic.QuadraticSplitPrime where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; -_) renaming (∣_∣ to ∣_∣ᶻ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans; ∣m∣n⇒∣m+n; ∣m∣n⇒∣m-n; ∣m+n∣m⇒∣n; ∣n⇒∣m*n; ∣m⇒∣m*n; ∣⇒∣ᵤ; ∣ᵤ⇒∣)
import Data.Integer.Divisibility as U
import Data.Nat.Divisibility as ND
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.RationalProductFormula using (val)
import NumberTheory.Valuation as V
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; norm; Regular; w)
open Z[√_] using (re; im)

-- pᵏ as an integer.
pw : ℕ → ℕ → ℤ
pw q k = + (base q ^ k)

record Root (d : ℤ) (q : ℕ) : Set where
  field
    ρ : ℕ → ℤ
    square : ∀ k → pw q k ∣ ρ k * ρ k - d
    cohere : ∀ k → pw q k ∣ ρ (suc k) - ρ k

open Root

-- The conjugate prime.
conj : ∀ {d q} → Root d q → Root d q
conj R = record
  { ρ = λ k → - ρ R k
  ; square = λ k → P.subst (pw _ k ∣_) (sq-neg (ρ R k) _) (square R k)
  ; cohere = λ k → P.subst (pw _ k ∣_) (neg-diff (ρ R (suc k)) (ρ R k)) (∣m⇒∣-m′ (cohere R k)) }
  where
  sq-neg : ∀ (r d : ℤ) → r * r - d ≡ (- r) * (- r) - d
  sq-neg = solve-∀
  neg-diff : ∀ (a b : ℤ) → - (a - b) ≡ - a - - b
  neg-diff = solve-∀
  ∣m⇒∣-m′ : ∀ {i m} → i ∣ m → i ∣ - m
  ∣m⇒∣-m′ = Data.Integer.Divisibility.Signed.∣m⇒∣-m

------------------------------------------------------------------------
-- Divisibility by prime powers

private
  nz-of : ∀ {z : ℤ} → z ≢ + 0 → NonZero ∣ z ∣ᶻ
  nz-of {z} h = ℕ.>-nonZero (NP.n≢0⇒n>0 (λ e → h (ZP.∣i∣≡0⇒i≡0 e)))

  pow-∣ : ∀ p {a b} → a ≤ b → (p ^ a) ND.∣ (p ^ b)
  pow-∣ p {a} {b} a≤b = P.subst ((p ^ a) ND.∣_) (P.sym eq) (ND.m∣m*n (p ^ (b ℕ.∸ a)))
    where eq : p ^ b ≡ p ^ a ℕ.* p ^ (b ℕ.∸ a)
          eq = P.trans (P.cong (p ^_) (P.sym (NP.m+[n∸m]≡n a≤b))) (NP.^-distribˡ-+-* p a (b ℕ.∸ a))

module Local (q : ℕ) where

  pw-mono : ∀ {k n} → k ≤ n → pw q k ∣ pw q n
  pw-mono k≤n = ∣ᵤ⇒∣ (pow-∣ (base q) k≤n)

  -- pᵏ ∣ z ⟺ k ≤ v_p(|z|).
  dvd≤ : ∀ z .{{_ : NonZero ∣ z ∣ᶻ}} k → pw q k ∣ z → k ≤ val q ∣ z ∣ᶻ
  dvd≤ z k h = Equivalence.to (V.divides⇔ q (V.factorize q ∣ z ∣ᶻ) k) (∣⇒∣ᵤ h)

  ≤dvd : ∀ z .{{_ : NonZero ∣ z ∣ᶻ}} k → k ≤ val q ∣ z ∣ᶻ → pw q k ∣ z
  ≤dvd z k h = ∣ᵤ⇒∣ (Equivalence.from (V.divides⇔ q (V.factorize q ∣ z ∣ᶻ) k) h)

  val-cong : ∀ {m n} .{{_ : NonZero m}} .{{_ : NonZero n}} → m ≡ n → val q m ≡ val q n
  val-cong refl = refl

------------------------------------------------------------------------
-- The valuation

module Valuation {d : ℤ} {q : ℕ} (pp : Prime (base q)) (R : Root d q) where

  open Local q

  lin : Root d q → ℕ → Z[√ d ] → ℤ
  lin S k a = re a + im a * ρ S k

  -- N a = (x + yρ)(x − yρ) + y²(ρ² − d).
  norm-eq : ∀ k a → norm a ≡ lin R k a * lin (conj R) k a + (im a * im a) * (ρ R k * ρ R k - d)
  norm-eq k (x +√ y) = go x y (ρ R k) d
    where go : ∀ x y r d → x * x - d * (y * y) ≡ (x + y * r) * (x + y * (- r)) + (y * y) * (r * r - d)
          go = solve-∀

  -- ρ coherence over a range: pᵏ ∣ ρₙ − ρₖ for k ≤ n.
  cohere* : ∀ j k → pw q k ∣ ρ R (j ℕ.+ k) - ρ R k
  cohere* zero k = divides (+ 0) (ZP.+-inverseʳ (ρ R k))
  cohere* (suc j) k = P.subst (pw q k ∣_) (split (ρ R (suc j ℕ.+ k)) (ρ R (j ℕ.+ k)) (ρ R k))
    (∣m∣n⇒∣m+n (∣-trans (pw-mono (NP.m≤n+m k j)) (cohere R (j ℕ.+ k))) (cohere* j k))
    where split : ∀ a b c → (a - b) + (b - c) ≡ a - c
          split = solve-∀

  shift : ∀ {k n} → k ≤ n → pw q k ∣ ρ R n - ρ R k
  shift {k} {n} k≤n with NP.m≤n⇒∃[o]m+o≡n k≤n
  ... | j , eq = P.subst (λ n′ → pw q k ∣ ρ R n′ - ρ R k) (P.trans (NP.+-comm j k) eq) (cohere* j k)

  -- If pᵏ ∣ x + yρₖ then pᵏ ∣ N a.
  lin⇒norm : ∀ k a → pw q k ∣ lin R k a → pw q k ∣ norm a
  lin⇒norm k a h = P.subst (pw q k ∣_) (P.sym (norm-eq k a))
    (∣m∣n⇒∣m+n (∣m⇒∣m*n (lin (conj R) k a) h) (∣n⇒∣m*n (im a * im a) (square R k)))

  -- A regular a and its exponent bound K = v_p(N a) + 1.
  module _ (a : Z[√ d ]) (r : Regular a) where
    nzN : NonZero ∣ norm a ∣ᶻ
    nzN = ℕ.>-nonZero (NP.n≢0⇒n>0 r)

    m K : ℕ
    m = w q a r
    K = suc m

    -- pᵏ ∣ N a only for k ≤ m.
    norm-bound : ∀ k → pw q k ∣ norm a → k ≤ m
    norm-bound k h = dvd≤ (norm a) {{nzN}} k h

    -- pᴷ does not divide N a.
    ¬norm-K : ¬ (pw q K ∣ norm a)
    ¬norm-K h = NP.1+n≰n (norm-bound K h)

    lin-ne : ∀ S → lin S K a ≢ + 0 → NonZero ∣ lin S K a ∣ᶻ
    lin-ne S h = nz-of h

    -- The error term y²(ρ_K² − d) is divisible by pᴷ.
    t : ℤ
    t = (im a * im a) * (ρ R K * ρ R K - d)

    t-div : pw q K ∣ t
    t-div = ∣n⇒∣m*n (im a * im a) (square R K)

    uu : ℤ
    uu = lin R K a * lin (conj R) K a

    uu-eq : uu ≡ norm a - t
    uu-eq = P.trans (P.sym (cancel uu t)) (P.cong (_- t) (P.sym (norm-eq K a)))
      where cancel : ∀ u t → (u + t) - t ≡ u
            cancel = solve-∀

    ¬K-uu : ¬ (pw q K ∣ uu)
    ¬K-uu h = ¬norm-K (P.subst (pw q K ∣_) (P.sym (norm-eq K a)) (∣m∣n⇒∣m+n h t-div))

    m-uu : pw q m ∣ uu
    m-uu = P.subst (pw q m ∣_) (P.sym uu-eq)
      (∣m∣n⇒∣m-n (≤dvd (norm a) {{nzN}} m NP.≤-refl) (∣-trans (pw-mono (NP.n≤1+n m)) t-div))

    uu-ne : uu ≢ + 0
    uu-ne e = ¬K-uu (divides (+ 0) e)

    nzuu : NonZero ∣ uu ∣ᶻ
    nzuu = nz-of uu-ne

    val-uu : val q ∣ uu ∣ᶻ {{nzuu}} ≡ m
    val-uu = NP.≤-antisym upper (dvd≤ uu {{nzuu}} m m-uu)
      where upper : val q ∣ uu ∣ᶻ {{nzuu}} ≤ m
            upper = NP.≮⇒≥ (λ lt → ¬K-uu (≤dvd uu {{nzuu}} K lt))

    u-ne : lin R K a ≢ + 0
    u-ne e = uu-ne (P.trans (P.cong (_* lin (conj R) K a) e) (ZP.*-zeroˡ (lin (conj R) K a)))

    u′-ne : lin (conj R) K a ≢ + 0
    u′-ne e = uu-ne (P.trans (P.cong (lin R K a *_) e) (ZP.*-zeroʳ (lin R K a)))

    -- The exponents of the two primes.
    v⁺ v⁻ : ℕ
    v⁺ = val q ∣ lin R K a ∣ᶻ {{nz-of u-ne}}
    v⁻ = val q ∣ lin (conj R) K a ∣ᶻ {{nz-of u′-ne}}

    -- N𝔭^{v_𝔭(a)} · N𝔭′^{v_𝔭′(a)} = p^{v_p(N a)}, as an equation of exponents.
    split-product : v⁺ ℕ.+ v⁻ ≡ m
    split-product = P.trans (P.sym (V.valuation-mul q pp ∣ lin R K a ∣ᶻ ∣ lin (conj R) K a ∣ᶻ {{nz-of u-ne}} {{nz-of u′-ne}}))
      (P.trans (val-cong {{_}} {{nzuu}} (P.sym (ZP.∣i*j∣≡∣i∣*∣j∣ (lin R K a) (lin (conj R) K a)))) val-uu)

  module _ (a : Z[√ d ]) (r : Regular a) where

    private
      lin-diff : ∀ k n → lin R n a - lin R k a ≡ im a * (ρ R n - ρ R k)
      lin-diff k n = go (re a) (im a) (ρ R n) (ρ R k)
        where go : ∀ x y s t → (x + y * s) - (x + y * t) ≡ y * (s - t)
              go = solve-∀

      lin-sum : ∀ k n → lin R k a + (lin R n a - lin R k a) ≡ lin R n a
      lin-sum k n = go (lin R k a) (lin R n a)
        where go : ∀ (x y : ℤ) → x + (y - x) ≡ y
              go = solve-∀

      lin-sub : ∀ k n → lin R n a - (lin R n a - lin R k a) ≡ lin R k a
      lin-sub k n = go (lin R k a) (lin R n a)
        where go : ∀ (x y : ℤ) → y - (y - x) ≡ x
              go = solve-∀

      diff-div : ∀ {k n} → k ≤ n → pw q k ∣ lin R n a - lin R k a
      diff-div {k} {n} k≤n = P.subst (pw q k ∣_) (P.sym (lin-diff k n)) (∣n⇒∣m*n (im a) (shift k≤n))

    -- a ∈ 𝔭ᵏ  ⟺  k ≤ v_𝔭(a).
    v-char⇒ : ∀ k → pw q k ∣ lin R k a → k ≤ v⁺ a r
    v-char⇒ k h = dvd≤ (lin R (K a r) a) {{nz-of (u-ne a r)}} k
      (P.subst (pw q k ∣_) (lin-sum k (K a r))
        (∣m∣n⇒∣m+n h (diff-div (NP.≤-trans (norm-bound a r k (lin⇒norm k a h)) (NP.n≤1+n _)))))

    v-char⇐ : ∀ k → k ≤ v⁺ a r → pw q k ∣ lin R k a
    v-char⇐ k k≤v = P.subst (pw q k ∣_) (lin-sub k (K a r))
      (∣m∣n⇒∣m-n (≤dvd (lin R (K a r) a) {{nz-of (u-ne a r)}} k k≤v) (diff-div k≤K))
      where k≤m : k ≤ m a r
            k≤m = NP.≤-trans k≤v (P.subst (v⁺ a r ≤_) (split-product a r) (NP.m≤m+n (v⁺ a r) (v⁻ a r)))
            k≤K : k ≤ K a r
            k≤K = NP.≤-trans k≤m (NP.n≤1+n _)
