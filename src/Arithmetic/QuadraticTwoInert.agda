{-# OPTIONS --safe --without-K #-}
-- The prime 2 for d ≡ 5 (mod 8): v₂(N(x + y√d)) is even.
--
-- ℤ[√d] has index 2 in the maximal order, where 2 is inert, so v₂(N a) = 2·v_𝔭(a). Directly:
--   x, y not both odd, one odd:  N is odd, v₂ = 0;
--   x, y both odd:               N = 8K + 4, v₂ = 2 (x² ≡ 1, dy² ≡ 5 mod 8, a(a+1) even);
--   x, y both even:              N(a) = 4·N(a/2), so v₂ N = 2 + v₂ N(a/2); induction on |x| + |y|.
-- Hence `halved-system` (n = 1, f = 2, v = v₂N/2) is a `ValSystem`.
module Arithmetic.QuadraticTwoInert where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
import Data.Nat.Tactic.RingSolver as NS
open import Data.Nat.Induction using (<-rec)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_; _-_ to _-ᶻ_; ∣_∣ to ∣_∣ᶻ)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_%ℕ_; _/ℕ_; a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m∣n⇒∣m-n; ∣m+n∣m⇒∣n; ∣m⇒∣m*n; ∣⇒∣ᵤ)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.RationalProductFormula using (val)
import NumberTheory.Valuation as V
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; norm; Regular; w)
open import Arithmetic.QuadraticSplitPrime using (pw; module Local)
open import Arithmetic.QuadraticTwoAdic using (P2; pw≡P2)
open import Arithmetic.QuadraticValSystems using (halved-system)
open import Arithmetic.HeightLeIdeal using (ValSystem)

parity : ∀ z → Σ ℤ (λ m → (z ≡ (+ 2) *ᶻ m) ⊎ (z ≡ (+ 2) *ᶻ m +ᶻ + 1))
parity z = z /ℕ 2 , go (z %ℕ 2) (n%ℕd<d z 2) (a≡a%ℕn+[a/ℕn]*n z 2)
  where
  go : ∀ r → r < 2 → z ≡ + r +ᶻ (z /ℕ 2) *ᶻ + 2 → (z ≡ (+ 2) *ᶻ (z /ℕ 2)) ⊎ (z ≡ (+ 2) *ᶻ (z /ℕ 2) +ᶻ + 1)
  go zero _ e = inj₁ (P.trans e (l0 (z /ℕ 2)))
    where l0 : ∀ m → + 0 +ᶻ m *ᶻ + 2 ≡ (+ 2) *ᶻ m
          l0 = solve-∀
  go (suc zero) _ e = inj₂ (P.trans e (l1 (z /ℕ 2)))
    where l1 : ∀ m → + 1 +ᶻ m *ᶻ + 2 ≡ (+ 2) *ᶻ m +ᶻ + 1
          l1 = solve-∀
  go (suc (suc r)) (s≤s (s≤s ())) _

-- a(a+1) is even.
pronic : ∀ a → Σ ℤ (λ T → a *ᶻ (a +ᶻ + 1) ≡ (+ 2) *ᶻ T)
pronic a with parity a
... | c , inj₁ e = c *ᶻ ((+ 2) *ᶻ c +ᶻ + 1) , P.trans (P.cong (λ z → z *ᶻ (z +ᶻ + 1)) e) (l c)
  where l : ∀ c → ((+ 2) *ᶻ c) *ᶻ ((+ 2) *ᶻ c +ᶻ + 1) ≡ (+ 2) *ᶻ (c *ᶻ ((+ 2) *ᶻ c +ᶻ + 1))
        l = solve-∀
... | c , inj₂ e = ((+ 2) *ᶻ c +ᶻ + 1) *ᶻ (c +ᶻ + 1) , P.trans (P.cong (λ z → z *ᶻ (z +ᶻ + 1)) e) (l c)
  where l : ∀ c → ((+ 2) *ᶻ c +ᶻ + 1) *ᶻ (((+ 2) *ᶻ c +ᶻ + 1) +ᶻ + 1) ≡ (+ 2) *ᶻ (((+ 2) *ᶻ c +ᶻ + 1) *ᶻ (c +ᶻ + 1))
        l = solve-∀

private
  no2 : ¬ (+ 2 ∣ + 1)
  no2 h = go (ND.∣⇒≤ (∣⇒∣ᵤ h))
    where go : ¬ (2 ≤ 1)
          go (s≤s ())
  no8 : ¬ (+ 8 ∣ + 4)
  no8 h = go (ND.∣⇒≤ (∣⇒∣ᵤ h))
    where go : ¬ (8 ≤ 4)
          go (s≤s (s≤s (s≤s (s≤s ()))))

module _ {q : ℕ} (pp : Prime (base q)) (b : base q ≡ 2) where
  open Local q

  odd-val : ∀ (N K : ℤ) .{{_ : NonZero ∣ N ∣ᶻ}} → N ≡ (+ 2) *ᶻ K +ᶻ + 1 → val q ∣ N ∣ᶻ ≡ 0
  odd-val N K e = NP.n≤0⇒n≡0 (NP.≮⇒≥ λ lt → no2 (∣m+n∣m⇒∣n
      (P.subst (+ 2 ∣_) e (P.subst (_∣ N) (pw≡P2 b 1) (≤dvd N 1 lt))) (divides K (ZP.*-comm (+ 2) K))))

  four-val : ∀ (N K : ℤ) .{{_ : NonZero ∣ N ∣ᶻ}} → N ≡ (+ 8) *ᶻ K +ᶻ + 4 → val q ∣ N ∣ᶻ ≡ 2
  four-val N K e = NP.≤-antisym (NP.≮⇒≥ λ lt → no8 (∣m+n∣m⇒∣n
      (P.subst (+ 8 ∣_) e (P.subst (_∣ N) (pw≡P2 b 3) (≤dvd N 3 lt))) (divides K (ZP.*-comm (+ 8) K))))
      (dvd≤ N 2 (P.subst (_∣ N) (P.sym (pw≡P2 b 2)) (divides ((+ 2) *ᶻ K +ᶻ + 1) (P.trans e (l K)))))
    where l : ∀ K → (+ 8) *ᶻ K +ᶻ + 4 ≡ ((+ 2) *ᶻ K +ᶻ + 1) *ᶻ P2 2
          l = solve-∀

  module _ (d t : ℤ) (hd : d ≡ + 5 +ᶻ (+ 8) *ᶻ t) where

    nz : ∀ (a : Z[√ d ]) → Regular a → NonZero ∣ norm a ∣ᶻ
    nz a r = ℕ.≢-nonZero r

    Nform : ∀ x y → norm {d} (x +√ y) ≡ x *ᶻ x -ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ (y *ᶻ y)
    Nform x y = P.cong (λ z → x *ᶻ x -ᶻ z *ᶻ (y *ᶻ y)) hd

    Ev : ℤ → ℤ → Set
    Ev x y = (r : Regular {d} (x +√ y)) → Σ ℕ (λ k → w {d} q (x +√ y) r ≡ k + k)


    odd-case : ∀ x y K → norm {d} (x +√ y) ≡ (+ 2) *ᶻ K +ᶻ + 1 → Ev x y
    odd-case x y K e r = 0 , odd-val (norm {d} (x +√ y)) K {{nz (x +√ y) r}} e

    eo : ∀ a b → Ev ((+ 2) *ᶻ a +ᶻ + 1) ((+ 2) *ᶻ b)
    eo a b = odd-case ((+ 2) *ᶻ a +ᶻ + 1) ((+ 2) *ᶻ b) ((+ 2) *ᶻ a *ᶻ a +ᶻ (+ 2) *ᶻ a -ᶻ (+ 10 +ᶻ + 16 *ᶻ t) *ᶻ (b *ᶻ b)) (P.trans (Nform ((+ 2) *ᶻ a +ᶻ + 1) ((+ 2) *ᶻ b)) (l a b t))
      where l : ∀ a b t → ((+ 2) *ᶻ a +ᶻ + 1) *ᶻ ((+ 2) *ᶻ a +ᶻ + 1) -ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ (((+ 2) *ᶻ b) *ᶻ ((+ 2) *ᶻ b))
                  ≡ (+ 2) *ᶻ ((+ 2) *ᶻ a *ᶻ a +ᶻ (+ 2) *ᶻ a -ᶻ (+ 10 +ᶻ + 16 *ᶻ t) *ᶻ (b *ᶻ b)) +ᶻ + 1
            l = solve-∀

    oe : ∀ a b → Ev ((+ 2) *ᶻ a) ((+ 2) *ᶻ b +ᶻ + 1)
    oe a b = odd-case ((+ 2) *ᶻ a) ((+ 2) *ᶻ b +ᶻ + 1) ((+ 2) *ᶻ a *ᶻ a -ᶻ (+ 10 +ᶻ + 16 *ᶻ t) *ᶻ (b *ᶻ b +ᶻ b) -ᶻ (+ 3 +ᶻ + 4 *ᶻ t)) (P.trans (Nform ((+ 2) *ᶻ a) ((+ 2) *ᶻ b +ᶻ + 1)) (l a b t))
      where l : ∀ a b t → ((+ 2) *ᶻ a) *ᶻ ((+ 2) *ᶻ a) -ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ (((+ 2) *ᶻ b +ᶻ + 1) *ᶻ ((+ 2) *ᶻ b +ᶻ + 1))
                  ≡ (+ 2) *ᶻ ((+ 2) *ᶻ a *ᶻ a -ᶻ (+ 10 +ᶻ + 16 *ᶻ t) *ᶻ (b *ᶻ b +ᶻ b) -ᶻ (+ 3 +ᶻ + 4 *ᶻ t)) +ᶻ + 1
            l = solve-∀

    oo : ∀ a b → Ev ((+ 2) *ᶻ a +ᶻ + 1) ((+ 2) *ᶻ b +ᶻ + 1)
    oo a b r = 1 , four-val (norm {d} (((+ 2) *ᶻ a +ᶻ + 1) +√ ((+ 2) *ᶻ b +ᶻ + 1))) (K (proj₁ (pronic a)) (proj₁ (pronic b))) {{nz (((+ 2) *ᶻ a +ᶻ + 1) +√ ((+ 2) *ᶻ b +ᶻ + 1)) r}} (eq (proj₂ (pronic a)) (proj₂ (pronic b)))
      where
      K : ℤ → ℤ → ℤ
      K T₁ T₂ = T₁ -ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ T₂ -ᶻ t -ᶻ + 1
      l1 : ∀ a b t → ((+ 2) *ᶻ a +ᶻ + 1) *ᶻ ((+ 2) *ᶻ a +ᶻ + 1) -ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ (((+ 2) *ᶻ b +ᶻ + 1) *ᶻ ((+ 2) *ᶻ b +ᶻ + 1))
           ≡ (+ 4) *ᶻ (a *ᶻ (a +ᶻ + 1)) -ᶻ (+ 4) *ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ (b *ᶻ (b +ᶻ + 1)) -ᶻ + 4 -ᶻ (+ 8) *ᶻ t
      l1 = solve-∀
      l2 : ∀ T₁ T₂ t → (+ 4) *ᶻ ((+ 2) *ᶻ T₁) -ᶻ (+ 4) *ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ ((+ 2) *ᶻ T₂) -ᶻ + 4 -ᶻ (+ 8) *ᶻ t
           ≡ (+ 8) *ᶻ (T₁ -ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ T₂ -ᶻ t -ᶻ + 1) +ᶻ + 4
      l2 = solve-∀
      eq : ∀ {T₁ T₂} → a *ᶻ (a +ᶻ + 1) ≡ (+ 2) *ᶻ T₁ → b *ᶻ (b +ᶻ + 1) ≡ (+ 2) *ᶻ T₂ →
           norm {d} (((+ 2) *ᶻ a +ᶻ + 1) +√ ((+ 2) *ᶻ b +ᶻ + 1)) ≡ (+ 8) *ᶻ K T₁ T₂ +ᶻ + 4
      eq {T₁} {T₂} h1 h2 = P.trans (Nform ((+ 2) *ᶻ a +ᶻ + 1) ((+ 2) *ᶻ b +ᶻ + 1)) (P.trans (l1 a b t)
        (P.trans (P.cong₂ (λ u v → (+ 4) *ᶻ u -ᶻ (+ 4) *ᶻ (+ 5 +ᶻ (+ 8) *ᶻ t) *ᶻ v -ᶻ + 4 -ᶻ (+ 8) *ᶻ t) h1 h2) (l2 T₁ T₂ t)))

    -- Both even: N(2a + 2b√d) = 4·N(a + b√d).
    ee : ∀ a b m → (∀ {m′} → m′ < m → ∀ x y → ∣ x ∣ᶻ + ∣ y ∣ᶻ ≡ m′ → Ev x y) →
         ∣ (+ 2) *ᶻ a ∣ᶻ + ∣ (+ 2) *ᶻ b ∣ᶻ ≡ m → Ev ((+ 2) *ᶻ a) ((+ 2) *ᶻ b)
    ee a b m ih hm r = suc k , chain
      where
      N′ : ℤ
      N′ = norm {d} (a +√ b)
      l : ∀ a b d → ((+ 2) *ᶻ a) *ᶻ ((+ 2) *ᶻ a) -ᶻ d *ᶻ (((+ 2) *ᶻ b) *ᶻ ((+ 2) *ᶻ b)) ≡ (+ 4) *ᶻ (a *ᶻ a -ᶻ d *ᶻ (b *ᶻ b))
      l = solve-∀
      eqN : norm {d} (((+ 2) *ᶻ a) +√ ((+ 2) *ᶻ b)) ≡ (+ 4) *ᶻ N′
      eqN = l a b d
      abs4 : ∀ z → ∣ (+ 4) *ᶻ z ∣ᶻ ≡ 4 * ∣ z ∣ᶻ
      abs4 z = ZP.∣i*j∣≡∣i∣*∣j∣ (+ 4) z
      r′ : Regular {d} (a +√ b)
      r′ z = r (P.trans (P.cong ∣_∣ᶻ eqN) (P.trans (abs4 N′) (P.cong (4 *_) z)))
      nzN′ : NonZero ∣ N′ ∣ᶻ
      nzN′ = nz (a +√ b) r′
      nz4 : NonZero (4 * ∣ N′ ∣ᶻ)
      nz4 = NP.m*n≢0 4 ∣ N′ ∣ᶻ {{_}} {{nzN′}}
      dbl : ∀ u v → 2 * u + 2 * v ≡ (u + v) + (u + v)
      dbl = NS.solve-∀
      m≡ : m ≡ (∣ a ∣ᶻ + ∣ b ∣ᶻ) + (∣ a ∣ᶻ + ∣ b ∣ᶻ)
      m≡ = P.trans (P.sym hm) (P.trans (P.cong₂ _+_ (ZP.∣i*j∣≡∣i∣*∣j∣ (+ 2) a) (ZP.∣i*j∣≡∣i∣*∣j∣ (+ 2) b)) (dbl ∣ a ∣ᶻ ∣ b ∣ᶻ))
      zero-N′ : ∣ a ∣ᶻ ≡ 0 → ∣ b ∣ᶻ ≡ 0 → ∣ N′ ∣ᶻ ≡ 0
      zero-N′ ea eb = P.cong ∣_∣ᶻ {x = N′} {y = + 0} (P.trans (P.cong₂ (λ (u v : ℤ) → u *ᶻ u -ᶻ d *ᶻ (v *ᶻ v)) (ZP.∣i∣≡0⇒i≡0 {a} ea) (ZP.∣i∣≡0⇒i≡0 {b} eb)) (z0 d))
        where z0 : ∀ d → + 0 *ᶻ + 0 -ᶻ d *ᶻ (+ 0 *ᶻ + 0) ≡ + 0
              z0 = solve-∀
      pos : 0 < ∣ a ∣ᶻ + ∣ b ∣ᶻ
      pos = NP.n≢0⇒n>0 (λ e → r′ (zero-N′ (NP.m+n≡0⇒m≡0 ∣ a ∣ᶻ e) (NP.m+n≡0⇒n≡0 ∣ a ∣ᶻ e)))
      lt : ∣ a ∣ᶻ + ∣ b ∣ᶻ < m
      lt = P.subst ((∣ a ∣ᶻ + ∣ b ∣ᶻ) <_) (P.sym m≡) (NP.m<m+n (∣ a ∣ᶻ + ∣ b ∣ᶻ) pos)
      IH : Σ ℕ (λ k → w {d} q (a +√ b) r′ ≡ k + k)
      IH = ih lt a b refl r′
      k : ℕ
      k = proj₁ IH
      nzN : NonZero ∣ norm {d} (((+ 2) *ᶻ a) +√ ((+ 2) *ᶻ b)) ∣ᶻ
      nzN = nz (((+ 2) *ᶻ a) +√ ((+ 2) *ᶻ b)) r
      s1 : val q ∣ norm {d} (((+ 2) *ᶻ a) +√ ((+ 2) *ᶻ b)) ∣ᶻ {{nzN}} ≡ val q (4 * ∣ N′ ∣ᶻ) {{nz4}}
      s1 = val-cong {{nzN}} {{nz4}} (P.trans (P.cong ∣_∣ᶻ eqN) (abs4 N′))
      s2 : val q (4 * ∣ N′ ∣ᶻ) {{nz4}} ≡ 2 + (proj₁ IH + proj₁ IH)
      s2 = P.trans (V.valuation-mul q pp 4 ∣ N′ ∣ᶻ {{_}} {{nzN′}})
             (P.cong₂ _+_ (four-val (+ 4) (+ 0) {{_}} refl) (proj₂ IH))
      fin : ∀ k → 2 + (k + k) ≡ (1 + k) + (1 + k)
      fin = NS.solve-∀
      chain : w {d} q (((+ 2) *ᶻ a) +√ ((+ 2) *ᶻ b)) r ≡ suc k + suc k
      chain = P.trans s1 (P.trans s2 (fin k))

    -- Main induction on |x| + |y|.
    ev-all : ∀ m x y → ∣ x ∣ᶻ + ∣ y ∣ᶻ ≡ m → Ev x y
    ev-all = <-rec (λ m → ∀ x y → ∣ x ∣ᶻ + ∣ y ∣ᶻ ≡ m → Ev x y) step
      where
      step : ∀ m → (∀ {m′} → m′ < m → ∀ x y → ∣ x ∣ᶻ + ∣ y ∣ᶻ ≡ m′ → Ev x y) → ∀ x y → ∣ x ∣ᶻ + ∣ y ∣ᶻ ≡ m → Ev x y
      step m ih x y hm with parity x | parity y
      ... | a , inj₁ ex | b , inj₁ ey = P.subst₂ Ev (P.sym ex) (P.sym ey)
              (ee a b m ih (P.trans (P.cong₂ (λ u v → ∣ u ∣ᶻ + ∣ v ∣ᶻ) (P.sym ex) (P.sym ey)) hm))
      ... | a , inj₁ ex | b , inj₂ ey = P.subst₂ Ev (P.sym ex) (P.sym ey) (oe a b)
      ... | a , inj₂ ex | b , inj₁ ey = P.subst₂ Ev (P.sym ex) (P.sym ey) (eo a b)
      ... | a , inj₂ ex | b , inj₂ ey = P.subst₂ Ev (P.sym ex) (P.sym ey) (oo a b)

-- v₂(N a) is even for every a ∈ ℤ[√d] of nonzero norm, d ≡ 5 (mod 8).
two-inert-system : ∀ {q} (pp : Prime (base q)) → base q ≡ 2 → (d t : ℤ) → d ≡ + 5 +ᶻ (+ 8) *ᶻ t → ValSystem d q
two-inert-system pp b d t hd = halved-system pp (λ { (x +√ y) r → ev-all pp b d t hd _ x y refl r })
