{-# OPTIONS --safe --without-K #-}
-- Additivity of the valuations at the two primes above a split prime, and the resulting `ValSystem`.
--
-- For a, b of nonzero norm, v_𝔭(ab) = v_𝔭(a) + v_𝔭(b). Put n = v_p(N(ab)) + 1 = v_p(N a) + v_p(N b) + 1 and
-- x_c = c₁ + c₂ρ_n. Then
--   (1) val x_c = v_𝔭(c) for c ∈ {a, b}, because x_c ≡ x′_c (mod pᴷ) for the precision K = v_p(N c) + 1 ≤ n that defines v_𝔭(c)
--       and val x′_c < K (`same-val`);
--   (2) x_{ab} ≡ x_a·x_b (mod pⁿ), since the difference is c₂c₂′(d − ρ_n²), where ρ_n² ≡ d (mod pⁿ);
--   (3) val(x_a·x_b) = v_𝔭(a) + v_𝔭(b) < n, since v_p is additive on ℤ∖{0}, and so val x_{ab} = v_𝔭(a) + v_𝔭(b) by (1)'s lemma.
-- Reference: Neukirch, Algebraic Number Theory, Ch. I, Prop. 8.3.
module Arithmetic.QuadraticSplitSystem where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_) renaming (∣_∣ to ∣_∣ᶻ; _*_ to _*ᶻ_; _-_ to _-ᶻ_; _+_ to _+ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-trans; ∣m∣n⇒∣m+n; ∣m∣n⇒∣m-n; ∣n⇒∣m*n; ∣m⇒∣-m)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.RationalProductFormula using (val)
import NumberTheory.Valuation as V
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; _⊗_; norm; Regular; regular-mul; w; w-mul)
open Z[√_] using (re; im)
open import Arithmetic.QuadraticSplitPrime
open import Arithmetic.HeightLeIdeal using (ValSystem)

private
  nz : ∀ {z : ℤ} → z ≢ + 0 → NonZero ∣ z ∣ᶻ
  nz {z} h = ℕ.>-nonZero (NP.n≢0⇒n>0 (λ e → h (ZP.∣i∣≡0⇒i≡0 e)))

  prod-ne : ∀ {x y : ℤ} → x ≢ + 0 → y ≢ + 0 → x *ᶻ y ≢ + 0
  prod-ne {x} {y} hx hy e = ℕ.≢-nonZero⁻¹ (∣ x ∣ᶻ * ∣ y ∣ᶻ) {{NP.m*n≢0 ∣ x ∣ᶻ ∣ y ∣ᶻ {{nz hx}} {{nz hy}}}}
    (P.trans (P.sym (ZP.∣i*j∣≡∣i∣*∣j∣ x y)) (P.cong ∣_∣ᶻ e))

module _ {d : ℤ} {q : ℕ} (pp : Prime (base q)) (R : Root d q) where

  open Local q
  open Valuation pp R

  -- Two integers congruent modulo pᴷ have the same valuation j < K, if one has.
  same-val : ∀ {x y : ℤ} {K j} (hy : y ≢ + 0) → val q ∣ y ∣ᶻ {{nz hy}} ≡ j → suc j ≤ K → pw q K ∣ x -ᶻ y →
    Σ (x ≢ + 0) (λ hx → val q ∣ x ∣ᶻ {{nz hx}} ≡ j)
  same-val {x} {y} {K} {j} hy ej sj≤K div = hx , NP.≤-antisym upper (dvd≤ x {{nz hx}} j pj-x)
    where
    pj-y : pw q j ∣ y
    pj-y = ≤dvd y {{nz hy}} j (NP.≤-reflexive (P.sym ej))
    pj-x : pw q j ∣ x
    pj-x = P.subst (pw q j ∣_) (lem x y) (∣m∣n⇒∣m+n (∣-trans (pw-mono (NP.≤-trans (NP.n≤1+n j) sj≤K)) div) pj-y)
      where lem : ∀ x y → (x -ᶻ y) +ᶻ y ≡ x
            lem = solve-∀
    hx : x ≢ + 0
    hx e = NP.<⇒≱ (NP.≤-trans (NP.n<1+n j) sj≤K) (P.subst (K ≤_) ej (dvd≤ y {{nz hy}} K py))
      where
      py : pw q K ∣ y
      py = P.subst (pw q K ∣_) (lem y) (∣m⇒∣-m (P.subst (λ z → pw q K ∣ z -ᶻ y) e div))
        where lem : ∀ y → - (+ 0 -ᶻ y) ≡ y
              lem = solve-∀
    upper : val q ∣ x ∣ᶻ {{nz hx}} ≤ j
    upper = NP.≮⇒≥ (λ lt → NP.1+n≰n (P.subst (suc j ≤_) ej (dvd≤ y {{nz hy}} (suc j) (py′ lt))))
      where
      py′ : suc j ≤ val q ∣ x ∣ᶻ {{nz hx}} → pw q (suc j) ∣ y
      py′ lt = P.subst (pw q (suc j) ∣_) (lem x y)
        (∣m∣n⇒∣m-n (≤dvd x {{nz hx}} (suc j) lt) (∣-trans (pw-mono sj≤K) div))
        where lem : ∀ x y → x -ᶻ (x -ᶻ y) ≡ y
              lem = solve-∀

  v⁺≤m : ∀ a r → v⁺ a r ≤ w q a r
  v⁺≤m a r = NP.≤-trans (NP.m≤m+n (v⁺ a r) (v⁻ a r)) (NP.≤-reflexive (split-product a r))

  lin-diff : ∀ c k n → lin R n c -ᶻ lin R k c ≡ im c *ᶻ (Root.ρ R n -ᶻ Root.ρ R k)
  lin-diff c k n = go (re c) (im c) (Root.ρ R n) (Root.ρ R k)
    where go : ∀ x y s t → (x +ᶻ y *ᶻ s) -ᶻ (x +ᶻ y *ᶻ t) ≡ y *ᶻ (s -ᶻ t)
          go = solve-∀

  -- For n ≥ K, x_n has the valuation v_𝔭(c).
  same-prec : ∀ c (r : Regular c) n → suc (w q c r) ≤ n →
    Σ (lin R n c ≢ + 0) (λ h → val q ∣ lin R n c ∣ᶻ {{nz h}} ≡ v⁺ c r)
  same-prec c r n le = same-val {x = lin R n c} {y = lin R (K c r) c} (u-ne c r) refl (ℕ.s≤s (v⁺≤m c r))
    (P.subst (pw q (K c r) ∣_) (P.sym (lin-diff c (K c r) n)) (∣n⇒∣m*n (im c) (shift le)))

  lin-mul : ∀ k a b → lin R k (a ⊗ b) -ᶻ lin R k a *ᶻ lin R k b ≡ (- (im a *ᶻ im b)) *ᶻ (Root.ρ R k *ᶻ Root.ρ R k -ᶻ d)
  lin-mul k (x +√ y) (u +√ v) = go x y u v (Root.ρ R k) d
    where go : ∀ x y u v r d → ((x *ᶻ u +ᶻ d *ᶻ (y *ᶻ v)) +ᶻ (x *ᶻ v +ᶻ y *ᶻ u) *ᶻ r) -ᶻ (x +ᶻ y *ᶻ r) *ᶻ (u +ᶻ v *ᶻ r)
                 ≡ (- (y *ᶻ v)) *ᶻ (r *ᶻ r -ᶻ d)
          go = solve-∀

  -- v_𝔭(ab) = v_𝔭(a) + v_𝔭(b).
  v⁺-mul : ∀ a b (ra : Regular a) (rb : Regular b) → v⁺ (a ⊗ b) (regular-mul a b ra rb) ≡ v⁺ a ra + v⁺ b rb
  v⁺-mul a b ra rb = proj₂ (same-val {x = lin R n (a ⊗ b)} {y = lin R n a *ᶻ lin R n b} {K = n} {j = v⁺ a ra + v⁺ b rb}
      hne ev lt (P.subst (pw q n ∣_) (P.sym (lin-mul n a b)) (∣n⇒∣m*n (- (im a *ᶻ im b)) (Root.square R n))))
    where
    n : ℕ
    n = K (a ⊗ b) (regular-mul a b ra rb)
    W : w q (a ⊗ b) (regular-mul a b ra rb) ≡ w q a ra + w q b rb
    W = w-mul q pp a b ra rb
    ha : Σ (lin R n a ≢ + 0) (λ h → val q ∣ lin R n a ∣ᶻ {{nz h}} ≡ v⁺ a ra)
    ha = same-prec a ra n (ℕ.s≤s (P.subst (w q a ra ≤_) (P.sym W) (NP.m≤m+n _ _)))
    hb : Σ (lin R n b ≢ + 0) (λ h → val q ∣ lin R n b ∣ᶻ {{nz h}} ≡ v⁺ b rb)
    hb = same-prec b rb n (ℕ.s≤s (P.subst (w q b rb ≤_) (P.sym W) (NP.m≤n+m _ _)))
    hne : lin R n a *ᶻ lin R n b ≢ + 0
    hne = prod-ne (proj₁ ha) (proj₁ hb)
    ev : val q ∣ lin R n a *ᶻ lin R n b ∣ᶻ {{nz hne}} ≡ v⁺ a ra + v⁺ b rb
    ev = P.trans (val-cong {{nz hne}} {{NP.m*n≢0 ∣ lin R n a ∣ᶻ ∣ lin R n b ∣ᶻ {{nz (proj₁ ha)}} {{nz (proj₁ hb)}}}}
                   (ZP.∣i*j∣≡∣i∣*∣j∣ (lin R n a) (lin R n b)))
         (P.trans (V.valuation-mul q pp ∣ lin R n a ∣ᶻ ∣ lin R n b ∣ᶻ {{nz (proj₁ ha)}} {{nz (proj₁ hb)}})
                  (P.cong₂ _+_ (proj₂ ha) (proj₂ hb)))
    lt : suc (v⁺ a ra + v⁺ b rb) ≤ n
    lt = ℕ.s≤s (NP.≤-trans (NP.+-mono-≤ (v⁺≤m a ra) (v⁺≤m b rb)) (NP.≤-reflexive (P.sym W)))

private
  pick : ℕ → ℕ → Fin 2 → ℕ
  pick x y zero = x
  pick x y (suc _) = y

split-system : ∀ {d q} → Prime (base q) → Root d q → ValSystem d q
split-system {d} {q} pp R = record
  { n = 2 ; f = λ _ → 1
  ; v = λ a r i → pick (Valuation.v⁺ pp R a r) (Valuation.v⁺ pp (conj R) a r) i
  ; v-irr = λ a r r′ i → irr a r r′ i
  ; v-mul = λ a b ra rb i → mul a b ra rb i
  ; sum = sm }
  where
  sm : ∀ a ra → 1 * Valuation.v⁺ pp R a ra + (1 * Valuation.v⁺ pp (conj R) a ra + 0) ≡ w q a ra
  sm a ra = P.trans (P.cong₂ _+_ (NP.*-identityˡ (Valuation.v⁺ pp R a ra))
                       (P.trans (NP.+-identityʳ _) (NP.*-identityˡ (Valuation.v⁺ pp (conj R) a ra))))
                    (Valuation.split-product pp R a ra)
  irr : ∀ a r r′ (i : Fin 2) → pick (Valuation.v⁺ pp R a r) (Valuation.v⁺ pp (conj R) a r) i ≡ pick (Valuation.v⁺ pp R a r′) (Valuation.v⁺ pp (conj R) a r′) i
  irr a r r′ zero = refl
  irr a r r′ (suc _) = refl
  mul : ∀ a b ra rb (i : Fin 2) → pick (Valuation.v⁺ pp R (a ⊗ b) (regular-mul a b ra rb)) (Valuation.v⁺ pp (conj R) (a ⊗ b) (regular-mul a b ra rb)) i
    ≡ pick (Valuation.v⁺ pp R a ra) (Valuation.v⁺ pp (conj R) a ra) i + pick (Valuation.v⁺ pp R b rb) (Valuation.v⁺ pp (conj R) b rb) i
  mul a b ra rb zero = v⁺-mul pp R a b ra rb
  mul a b ra rb (suc _) = v⁺-mul pp (conj R) a b ra rb
