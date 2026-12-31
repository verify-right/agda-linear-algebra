{-# OPTIONS --safe --without-K #-}
-- Even powers of the companion matrix through 1/graeffe P.
--
-- Let C be the companion matrix of XⁿP(1/X) (`Matrix.SharpTraceCompanion`), wₜ = (Cᵗ)_{ab} an entry sequence,
-- Q = graeffe P and h the coefficients of 1/Q (`Algebra.GraeffeGrowth`). Put u = P ⊛ w, zero from n on, and
-- v = P(−T) ⊛ u, zero from 2n on. Since Q(T²) = P(T)·P(−T) (`graeffe-identity`),
--   `even-identity`: w_N = Σ_{t<2n} v_t·h₂(N − t), where h₂ = `spread` h has h₂(2r) = h_r and h₂(2r+1) = 0;
--   `even-entry`: if |h_r| ≤ K·Dʳ with D ≥ 1, then |w_{2k}| ≤ A·K·Dᵏ with A = Σ_{t<2n} |v_t|.
-- `dilate-spread`: dilate p ⊛ spread s = spread (p ⊛ s), so Q(T²) ⊛ h₂ = δ; the identity follows by
-- cancelling Q(T²) (`⊛-cancel`). Only even arguments of h₂ are nonzero, so only hᵣ with r ≤ k enter w_{2k}.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Matrix.SharpTraceEven (K : DiscreteOrderedField) (m : ℕ)
  (c : ℕ → DiscreteOrderedField.Carrier K) (c0 : c 0 ≡ DiscreteOrderedField.1# K) where

import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Polynomial.ListRing commutativeRing using (Poly; coeff; const; _*ₚ_; hd; tl; at; coeffs; coeff-neg; polyRing)
open import Polynomial.PowerSumRecursion commutativeRing using (Series; delay; _⊛_; ⊛-assoc; ⊛-congᵖ; ⊛-congˢ; ⊛-coeff; ⊛-zero; ⊛-cancel)
open import Polynomial.LogDerivative commutativeRing using (series; coeff-series)
open import Polynomial.Graeffe commutativeRing using (graeffe; dilate; negateVar; graeffe-identity)
open import Polynomial.BoundedSum commutativeRing using (sumN; sumN-head)
open import Algebra.GraeffeGrowth commutativeRing using (δ; inverse-⊛) renaming (h to hseq; hQ to hQ′)
open import Algebra.GraeffeGrowthBound K using (∣_∣; abs-0; abs-nonneg; abs-triangle; abs-*-le; pow-nonneg; pow-le-exp)
open import Matrix.TraceSquareBound K using (power; _^_)
open import Matrix.SharpTraceCompanion K m c c0 using (g; companion-recurrence)
open import Matrix.Companion commutativeRing m g using (n; C)

------------------------------------------------------------------------
-- Spreading a sequence to even indices.

spread : Series → Series
spread s zero = s 0
spread s (suc zero) = 0#
spread s (suc (suc j)) = spread (λ r → s (suc r)) j

private
  spread-zero : ∀ f → (∀ j → f j ≡ 0#) → ∀ N → spread f N ≡ 0#
  spread-zero f z zero = z 0
  spread-zero f z (suc zero) = refl
  spread-zero f z (suc (suc N)) = spread-zero (λ r → f (suc r)) (λ j → z (suc j)) N

  spread-lin : ∀ a f g N → spread (λ M → a * f M + g M) N ≡ a * spread f N + spread g N
  spread-lin a f g zero = refl
  spread-lin a f g (suc zero) = sym (trans (+-identityʳ _) (zeroʳ a))
  spread-lin a f g (suc (suc N)) = spread-lin a (λ r → f (suc r)) (λ r → g (suc r)) N

dilate-spread : ∀ p s N → (dilate p ⊛ spread s) N ≡ spread (p ⊛ s) N
dilate-spread [] s N = sym (spread-zero (λ _ → 0#) (λ _ → refl) N)
dilate-spread (a ∷ p) s zero = refl
dilate-spread (a ∷ p) s (suc zero) = trans (cong₂ _+_ (zeroʳ a) (trans (+-identityʳ _) (zeroˡ _))) (+-identityˡ 0#)
dilate-spread (a ∷ p) s (suc (suc N)) =
  trans (cong₂ _+_ refl (trans (cong (_+ (dilate p ⊛ spread s) N) (zeroˡ _)) (trans (+-identityˡ _) (dilate-spread p s N))))
    (sym (spread-lin a (λ r → s (suc r)) (p ⊛ s) N))

spread-δ : ∀ N → spread δ N ≡ δ N
spread-δ zero = refl
spread-δ (suc zero) = refl
spread-δ (suc (suc N)) = spread-zero (λ _ → 0#) (λ _ → refl) N

------------------------------------------------------------------------
-- Support.

private
  coeff-series-high : ∀ L f t → L ℕ.≤ t → coeff (series L f) t ≡ 0#
  coeff-series-high zero f t _ = refl
  coeff-series-high (suc L) f (suc t) (s≤s le) = coeff-series-high L (λ r → f (suc r)) t le

  coeff-negateVar-high : ∀ p d → (∀ t → d ℕ.≤ t → coeff p t ≡ 0#) → ∀ t → d ℕ.≤ t → coeff (negateVar p) t ≡ 0#
  coeff-negateVar-high [] d hp t _ = refl
  coeff-negateVar-high (a ∷ p) d hp zero le = hp 0 le
  coeff-negateVar-high (a ∷ p) d hp (suc t) le =
    trans (coeff-neg (negateVar p) t) (trans (cong -_ (coeff-negateVar-high p (ℕ.pred d) hp′ t (pred-le d le))) neg-0)
    where
    pred-le : ∀ d → d ℕ.≤ suc t → ℕ.pred d ℕ.≤ t
    pred-le zero _ = z≤n
    pred-le (suc d) (s≤s le) = le
    hp′ : ∀ t′ → ℕ.pred d ℕ.≤ t′ → coeff p t′ ≡ 0#
    hp′ t′ le′ = hp (suc t′) (up d le′)
      where
      up : ∀ d → ℕ.pred d ℕ.≤ t′ → d ℕ.≤ suc t′
      up zero _ = z≤n
      up (suc d) le = s≤s le

  ⊛-support : ∀ p (u : Series) L d → (∀ t → d ℕ.≤ t → coeff p t ≡ 0#) → (∀ M → L ℕ.≤ M → u M ≡ 0#) →
    ∀ N → d ℕ.+ L ℕ.≤ suc N → (p ⊛ u) N ≡ 0#
  ⊛-support [] u L d hp hu N le = refl
  ⊛-support (a ∷ p) u L zero hp hu N le = ⊛-zero (a ∷ p) u (coeffs λ t → hp t z≤n) N
  ⊛-support (a ∷ p) u L (suc d) hp hu N (s≤s le) =
    trans (cong₂ _+_ (trans (cong (a *_) (hu N (NP.m+n≤o⇒n≤o d le))) (zeroʳ a)) (tail N le)) (+-identityˡ 0#)
    where
    tail : ∀ N → d ℕ.+ L ℕ.≤ N → delay (p ⊛ u) N ≡ 0#
    tail zero _ = refl
    tail (suc N) le = ⊛-support p u L d (λ t le′ → hp (suc t) (s≤s le′)) hu N le

------------------------------------------------------------------------
-- The identity.

P : Poly
P = series (suc n) c

hP : hd P ≡ 1#
hP = c0

h : Series
h = hseq P hP

module Entry (a b : Fin n) where

  w : Series
  w t = power C t a b

  u : Series
  u N = (P ⊛ w) N

  u-zero : ∀ N → n ℕ.≤ N → u N ≡ 0#
  u-zero N le = subst (λ M → (P ⊛ w) M ≡ 0#) (NP.m∸n+n≡m le) (companion-recurrence (N ℕ.∸ n) a b)

  v : Series
  v N = (negateVar P ⊛ u) N

  v-zero : ∀ N → n ℕ.+ n ℕ.≤ N → v N ≡ 0#
  v-zero N le = ⊛-support (negateVar P) u n (suc n)
    (coeff-negateVar-high P (suc n) (coeff-series-high (suc n) c)) u-zero N (s≤s le)

  V : Poly
  V = series (n ℕ.+ n) v

  coeff-V : ∀ N → coeff V N ≡ v N
  coeff-V N with N NP.<? n ℕ.+ n
  ... | yes lt = coeff-series (n ℕ.+ n) v N lt
  ... | no ge = trans (coeff-series-high (n ℕ.+ n) v N (NP.≮⇒≥ ge)) (sym (v-zero N (NP.≮⇒≥ ge)))

  even-identity : ∀ N → w N ≡ (V ⊛ spread h) N
  even-identity = ⊛-cancel (dilate Q) (trans (hd-dilate Q) (hQ′ P hP)) same
    where
    open ≡-Reasoning
    Q = graeffe P
    hd-dilate : ∀ p → hd (dilate p) ≡ hd p
    hd-dilate [] = refl
    hd-dilate (x ∷ p) = refl
    module PR = CommutativeRing polyRing
    same : ∀ N → (dilate Q ⊛ w) N ≡ (dilate Q ⊛ (V ⊛ spread h)) N
    same N = begin
      (dilate Q ⊛ w) N                          ≡⟨ ⊛-congᵖ w (graeffe-identity P) N ⟩
      ((P *ₚ negateVar P) ⊛ w) N                ≡⟨ ⊛-congᵖ w (PR.*-comm P (negateVar P)) N ⟩
      ((negateVar P *ₚ P) ⊛ w) N                ≡⟨ ⊛-assoc (negateVar P) P w N ⟩
      v N                                       ≡⟨ sym (coeff-V N) ⟩
      coeff V N                                 ≡⟨ sym (at (PR.*-identityʳ V) N) ⟩
      coeff (V *ₚ const 1#) N                   ≡⟨ sym (⊛-coeff V (const 1#) N) ⟩
      (V ⊛ coeff (const 1#)) N                  ≡⟨ ⊛-congˢ V (λ M → trans (one M) (sym (trans (dilate-spread Q h M)
                                                     (trans (cong (λ f → spread f M) refl) (trans (spread-cong M) (spread-δ M)))))) N ⟩
      (V ⊛ (dilate Q ⊛ spread h)) N             ≡⟨ sym (⊛-assoc V (dilate Q) (spread h) N) ⟩
      ((V *ₚ dilate Q) ⊛ spread h) N            ≡⟨ ⊛-congᵖ (spread h) (PR.*-comm V (dilate Q)) N ⟩
      ((dilate Q *ₚ V) ⊛ spread h) N            ≡⟨ ⊛-assoc (dilate Q) V (spread h) N ⟩
      (dilate Q ⊛ (V ⊛ spread h)) N             ∎
      where
      one : ∀ M → coeff (const 1#) M ≡ δ M
      one zero = refl
      one (suc M) = refl
      spread-cong : ∀ M → spread (Q ⊛ h) M ≡ spread δ M
      spread-cong M = spread-ext (λ j → inverse-⊛ Q (hQ′ P hP) j) M
        where
        spread-ext : ∀ {f g} → (∀ j → f j ≡ g j) → ∀ M → spread f M ≡ spread g M
        spread-ext e zero = e 0
        spread-ext e (suc zero) = refl
        spread-ext e (suc (suc M)) = spread-ext (λ j → e (suc j)) M

------------------------------------------------------------------------
-- Bounds.

private
  sumN-nonneg : ∀ L (f : Series) → (∀ t → 0# ≤ f t) → 0# ≤ sumN L f
  sumN-nonneg zero f h = ≤-refl
  sumN-nonneg (suc L) f h = subst (_≤ sumN L f + f L) (+-identityˡ 0#) (+-mono (sumN-nonneg L f h) (h L))

  ⊛-bound : ∀ L (f s : Series) N B → 0# ≤ B → (∀ j → j ℕ.≤ N → ∣ s j ∣ ≤ B) →
    ∣ (series L f ⊛ s) N ∣ ≤ sumN L (λ t → ∣ f t ∣) * B
  ⊛-bound zero f s N B B≥0 hs = subst (_≤ 0# * B) (sym abs-0) (≤-reflexive (sym (zeroˡ B)))
  ⊛-bound (suc L) f s N B B≥0 hs = ≤-trans (abs-triangle _ _)
    (≤-trans (+-mono (abs-*-le ≤-refl (hs N NP.≤-refl)) (tail N hs))
      (≤-reflexive (trans (sym (distribʳ B _ _)) (cong (_* B) (sym (sumN-head L (λ t → ∣ f t ∣)))))))
    where
    rest = sumN L (λ t → ∣ f (suc t) ∣)
    tail : ∀ N → (∀ j → j ℕ.≤ N → ∣ s j ∣ ≤ B) → ∣ delay (series L (λ t → f (suc t)) ⊛ s) N ∣ ≤ rest * B
    tail zero _ = subst (_≤ rest * B) (sym abs-0) (*-nonneg (sumN-nonneg L _ (λ t → abs-nonneg _)) B≥0)
    tail (suc N) hs′ = ⊛-bound L (λ t → f (suc t)) s N B B≥0 (λ j le → hs′ j (NP.m≤n⇒m≤1+n le))

  spread-bound : ∀ k (s : Series) B → 0# ≤ B → (∀ r → r ℕ.≤ k → ∣ s r ∣ ≤ B) →
    ∀ j → j ℕ.≤ k ℕ.+ k → ∣ spread s j ∣ ≤ B
  spread-bound k s B B≥0 hs zero _ = hs 0 z≤n
  spread-bound k s B B≥0 hs (suc zero) _ = subst (_≤ B) (sym abs-0) B≥0
  spread-bound (suc k) s B B≥0 hs (suc (suc j)) (s≤s le) =
    spread-bound k (λ r → s (suc r)) B B≥0 (λ r le′ → hs (suc r) (s≤s le′)) j
      (NP.≤-pred (subst (suc j ℕ.≤_) (NP.+-suc k k) le))

module Bound (Kc D : Carrier) (K≥0 : 0# ≤ Kc) (D≥1 : 1# ≤ D) (hb : ∀ r → ∣ h r ∣ ≤ Kc * D ^ r) (a b : Fin n) where
  open Entry a b

  A : Carrier
  A = sumN (n ℕ.+ n) (λ t → ∣ v t ∣)

  A-nonneg : 0# ≤ A
  A-nonneg = sumN-nonneg (n ℕ.+ n) _ (λ t → abs-nonneg (v t))

  even-entry : ∀ k → ∣ power C (k ℕ.+ k) a b ∣ ≤ A * (Kc * D ^ k)
  even-entry k = subst (λ x → ∣ x ∣ ≤ A * (Kc * D ^ k)) (sym (even-identity (k ℕ.+ k)))
    (⊛-bound (n ℕ.+ n) v (spread h) (k ℕ.+ k) (Kc * D ^ k) (*-nonneg K≥0 (pow-nonneg k (≤-trans 0≤1 D≥1)))
      (spread-bound k h (Kc * D ^ k) (*-nonneg K≥0 (pow-nonneg k (≤-trans 0≤1 D≥1)))
        (λ r le → ≤-trans (hb r) (*-mono-nonneg K≥0 (pow-le-exp D≥1 le)))))
