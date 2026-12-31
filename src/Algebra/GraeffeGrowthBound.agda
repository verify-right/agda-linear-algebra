{-# OPTIONS --safe --without-K #-}
-- Growth of a sequence from a Newton-type recurrence, over a discrete ordered field.
--
-- Suppose (m+1)·h_{m+1} = Σ_{j≤m} b_{j+1} h_{m−j} (`Algebra.GraeffeGrowth.recurrence-shift`) and
-- |b_{j}| ≤ C·qʲ for j ≥ 1. For D > q:
--   `conv-bound`: if |hᵢ| ≤ K·Dⁱ for i ≤ m and |fⱼ| ≤ c·qʲ, then (D − q)·|Σ_{j≤m} fⱼ h_{m−j}| ≤ c·K·D^{m+1};
--   `Growth.growth`: if C·q ≤ T·(D − q) and the bound |hₖ| ≤ K·Dᵏ holds for k = 0 and for 0 < k < T,
--     then it holds for all k;
--   `growth-coarse`: |hₖ| ≤ ((1 + C)·q)ᵏ (D = q + Cq, T = 1, K = 1);
--   `growth-fine`: |hₖ| ≤ (1 + C)ᵀ·(q + ε)ᵏ whenever C·q ≤ T·ε, ε > 0.
-- The geometric sums are bounded by telescoping, (D − q)·Σ_{j≤m} q^{j+1}D^{m−j} ≤ q·D^{m+1}, so no
-- division and no infinite series occur.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)

module Algebra.GraeffeGrowthBound (K : DiscreteOrderedField) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Polynomial.PowerSumRecursion commutativeRing using (Series; _⊛_)
open import Polynomial.LogDerivative commutativeRing using (series)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid commutativeRing) using (_×_)
open import Matrix.TraceSquareBound K using (_^_)

------------------------------------------------------------------------
-- Absolute value.

∣_∣ : Carrier → Carrier
∣ x ∣ with 0# ≤? x
... | yes _ = x
... | no _ = - x

private
  neg-nonneg : ∀ {x} → x ≤ 0# → 0# ≤ - x
  neg-nonneg h = subst (_≤ _) neg-0 (neg-antimono h)

  neg-nonpos : ∀ {x} → 0# ≤ x → - x ≤ 0#
  neg-nonpos h = subst (_ ≤_) neg-0 (neg-antimono h)

abs-cases : ∀ x → ∣ x ∣ ≡ x ⊎ ∣ x ∣ ≡ - x
abs-cases x with 0# ≤? x
... | yes _ = inj₁ refl
... | no _ = inj₂ refl

abs-nonneg : ∀ x → 0# ≤ ∣ x ∣
abs-nonneg x with 0# ≤? x
... | yes p = p
... | no np = neg-nonneg (<⇒≤ np)

abs-ge : ∀ x → x ≤ ∣ x ∣
abs-ge x with 0# ≤? x
... | yes p = ≤-refl
... | no np = ≤-trans (<⇒≤ np) (neg-nonneg (<⇒≤ np))

abs-ge-neg : ∀ x → - x ≤ ∣ x ∣
abs-ge-neg x with 0# ≤? x
... | yes p = ≤-trans (neg-nonpos p) p
... | no np = ≤-refl

abs-le : ∀ {x y} → x ≤ y → - x ≤ y → ∣ x ∣ ≤ y
abs-le {x} {y} h₁ h₂ with abs-cases x
... | inj₁ e = subst (_≤ y) (sym e) h₁
... | inj₂ e = subst (_≤ y) (sym e) h₂

abs-0 : ∣ 0# ∣ ≡ 0#
abs-0 with abs-cases 0#
... | inj₁ e = e
... | inj₂ e = trans e neg-0

abs-1 : ∣ 1# ∣ ≡ 1#
abs-1 with 0# ≤? 1#
... | yes _ = refl
... | no n = ⊥-elim (n 0≤1)

abs-triangle : ∀ x y → ∣ x + y ∣ ≤ ∣ x ∣ + ∣ y ∣
abs-triangle x y = abs-le (+-mono (abs-ge x) (abs-ge y))
  (subst (_≤ ∣ x ∣ + ∣ y ∣) (solve 2 (λ x y → :- x :+ :- y := :- (x :+ y)) refl x y) (+-mono (abs-ge-neg x) (abs-ge-neg y)))

private
  signed-le : ∀ z w → 0# ≤ w → w ≡ z ⊎ w ≡ - z → ∣ z ∣ ≤ w
  signed-le z w w≥0 (inj₁ e) = abs-le (≤-reflexive (sym e))
    (≤-trans (subst (_≤ 0#) (cong -_ e) (neg-nonpos w≥0)) w≥0)
  signed-le z w w≥0 (inj₂ e) = abs-le
    (≤-trans (subst (_≤ 0#) (trans (cong -_ e) (neg-neg z)) (neg-nonpos w≥0)) w≥0) (≤-reflexive (sym e))

  mul-mono : ∀ {a b A B} → 0# ≤ a → 0# ≤ b → a ≤ A → b ≤ B → a * b ≤ A * B
  mul-mono {a} {b} {A} {B} a≥0 b≥0 aA bB = ≤-trans (*-mono-nonneg a≥0 bB)
    (subst₂ _≤_ (*-comm B a) (*-comm B A) (*-mono-nonneg (≤-trans b≥0 bB) aA))

abs-* : ∀ x y → ∣ x * y ∣ ≤ ∣ x ∣ * ∣ y ∣
abs-* x y = signed-le (x * y) _ (*-nonneg (abs-nonneg x) (abs-nonneg y)) (cases (abs-cases x) (abs-cases y))
  where
  cases : ∣ x ∣ ≡ x ⊎ ∣ x ∣ ≡ - x → ∣ y ∣ ≡ y ⊎ ∣ y ∣ ≡ - y →
    ∣ x ∣ * ∣ y ∣ ≡ x * y ⊎ ∣ x ∣ * ∣ y ∣ ≡ - (x * y)
  cases (inj₁ ex) (inj₁ ey) = inj₁ (cong₂ _*_ ex ey)
  cases (inj₁ ex) (inj₂ ey) = inj₂ (trans (cong₂ _*_ ex ey) (solve 2 (λ x y → x :* :- y := :- (x :* y)) refl x y))
  cases (inj₂ ex) (inj₁ ey) = inj₂ (trans (cong₂ _*_ ex ey) (solve 2 (λ x y → :- x :* y := :- (x :* y)) refl x y))
  cases (inj₂ ex) (inj₂ ey) = inj₁ (trans (cong₂ _*_ ex ey) (solve 2 (λ x y → :- x :* :- y := x :* y) refl x y))

abs-*-le : ∀ {x y X Y} → ∣ x ∣ ≤ X → ∣ y ∣ ≤ Y → ∣ x * y ∣ ≤ X * Y
abs-*-le {x} {y} hx hy = ≤-trans (abs-* x y) (mul-mono (abs-nonneg x) (abs-nonneg y) hx hy)

abs-scale-ge : ∀ {a} x → 0# ≤ a → a * ∣ x ∣ ≤ ∣ a * x ∣
abs-scale-ge {a} x a≥0 with abs-cases x
... | inj₁ e = subst (_≤ ∣ a * x ∣) (cong (a *_) (sym e)) (abs-ge (a * x))
... | inj₂ e = subst (_≤ ∣ a * x ∣) (trans (solve 2 (λ a x → :- (a :* x) := a :* :- x) refl a x) (cong (a *_) (sym e)))
  (abs-ge-neg (a * x))

------------------------------------------------------------------------
-- Powers and natural multiples.

pow-nonneg : ∀ {x} k → 0# ≤ x → 0# ≤ x ^ k
pow-nonneg zero _ = 0≤1
pow-nonneg (suc k) h = *-nonneg h (pow-nonneg k h)

pow-mono : ∀ {x y} k → 0# ≤ x → x ≤ y → x ^ k ≤ y ^ k
pow-mono zero _ _ = ≤-refl
pow-mono (suc k) x≥0 xy = mul-mono x≥0 (pow-nonneg k x≥0) xy (pow-mono k x≥0 xy)

pow-ge1 : ∀ {x} k → 1# ≤ x → 1# ≤ x ^ k
pow-ge1 zero _ = ≤-refl
pow-ge1 {x} (suc k) h = subst (_≤ x ^ suc k) (*-identityˡ 1#) (mul-mono 0≤1 0≤1 h (pow-ge1 k h))

pow-le-exp : ∀ {x k T} → 1# ≤ x → k ℕ.≤ T → x ^ k ≤ x ^ T
pow-le-exp {T = T} h z≤n = pow-ge1 T h
pow-le-exp {x} h (s≤s le) = *-mono-nonneg (≤-trans 0≤1 h) (pow-le-exp h le)

pow-* : ∀ x y k → (x * y) ^ k ≡ x ^ k * y ^ k
pow-* x y zero = sym (*-identityˡ 1#)
pow-* x y (suc k) = trans (cong (x * y *_) (pow-* x y k))
  (solve 4 (λ x y a b → x :* y :* (a :* b) := x :* a :* (y :* b)) refl x y (x ^ k) (y ^ k))

×-one : ∀ n x → n × x ≡ (n × 1#) * x
×-one zero x = sym (zeroˡ x)
×-one (suc n) x = trans (cong (x +_) (×-one n x)) (solve 2 (λ x a → x :+ a :* x := (con (ℤ+ 1) :+ a) :* x) refl x (n × 1#))
  where open import Data.Integer.Base using () renaming (+_ to ℤ+)

×-nonneg : ∀ n → 0# ≤ n × 1#
×-nonneg zero = ≤-refl
×-nonneg (suc n) = subst (_≤ 1# + n × 1#) (+-identityˡ 0#) (+-mono 0≤1 (×-nonneg n))

×-pos : ∀ n → 0# < suc n × 1#
×-pos n le = 0<1 (≤-trans (subst (_≤ 1# + n × 1#) (+-identityʳ 1#) (+-monoʳ-≤ 1# (×-nonneg n))) le)

×-mono : ∀ {T k} → T ℕ.≤ k → T × 1# ≤ k × 1#
×-mono {k = k} z≤n = ×-nonneg k
×-mono (s≤s le) = +-monoʳ-≤ 1# (×-mono le)

private
  ≤⇒diff-nonneg : ∀ {p q} → p ≤ q → 0# ≤ q - p
  ≤⇒diff-nonneg {p} {q} h = subst (_≤ q - p) (-‿inverseʳ p) (+-monoˡ-≤ (- p) h)

rmono : ∀ {x y z} → 0# ≤ z → x ≤ y → x * z ≤ y * z
rmono {x} {y} {z} z≥0 h = subst₂ _≤_ (*-comm z x) (*-comm z y) (*-mono-nonneg z≥0 h)

cancel-left : ∀ {a x y} → 0# < a → a * x ≤ a * y → x ≤ y
cancel-left {a} {x} {y} a>0 h = diff-nonneg⇒≤ (cancel-nonneg a>0
  (subst (0# ≤_) (solve 3 (λ a x y → a :* y :- a :* x := a :* (y :- x)) refl a x y) (≤⇒diff-nonneg h)))

------------------------------------------------------------------------
-- The convolution bound.

module Convolution (q D Kc : Carrier) (q≥0 : 0# ≤ q) (q≤D : q ≤ D) (K≥0 : 0# ≤ Kc) where

  private
    D≥0 : 0# ≤ D
    D≥0 = ≤-trans q≥0 q≤D

    D-q≥0 : 0# ≤ D - q
    D-q≥0 = ≤⇒diff-nonneg q≤D

    sub-le : ∀ {Y} → 0# ≤ Y → (D - q) * Y ≤ D * Y
    sub-le {Y} Y≥0 = subst₂ _≤_ (+-identityʳ _) (solve 3 (λ D q Y → (D :- q) :* Y :+ q :* Y := D :* Y) refl D q Y)
      (+-monoʳ-≤ ((D - q) * Y) (*-nonneg q≥0 Y≥0))

  conv-bound : ∀ N (f s : Series) c m → 0# ≤ c → (∀ j → ∣ f j ∣ ≤ c * q ^ j) →
    (∀ i → i ℕ.≤ m → ∣ s i ∣ ≤ Kc * D ^ i) →
    (D - q) * ∣ (series N f ⊛ s) m ∣ ≤ c * Kc * D ^ suc m
  conv-bound zero f s c m c≥0 hf hs = subst (_≤ c * Kc * D ^ suc m) (sym (trans (cong ((D - q) *_) abs-0) (zeroʳ _)))
    (*-nonneg (*-nonneg c≥0 K≥0) (pow-nonneg (suc m) D≥0))
  conv-bound (suc N) f s c zero c≥0 hf hs = ≤-trans (*-mono-nonneg D-q≥0 first)
    (≤-trans (sub-le (*-nonneg (*-nonneg c≥0 0≤1) (*-nonneg K≥0 0≤1)))
      (≤-reflexive (solve 3 (λ D c K → D :* ((c :* con (ℤ+ 1)) :* (K :* con (ℤ+ 1))) := c :* K :* (D :* con (ℤ+ 1))) refl D c Kc)))
    where
    open import Data.Integer.Base using () renaming (+_ to ℤ+)
    first : ∣ f 0 * s 0 + 0# ∣ ≤ (c * 1#) * (Kc * 1#)
    first = subst (λ t → ∣ t ∣ ≤ _) (sym (+-identityʳ _)) (abs-*-le (hf 0) (hs 0 z≤n))
  conv-bound (suc N) f s c (suc m) c≥0 hf hs = ≤-trans (*-mono-nonneg D-q≥0 (abs-triangle _ R))
    (≤-trans (≤-reflexive (distribˡ (D - q) _ _))
      (≤-trans (+-mono (*-mono-nonneg D-q≥0 first) ih)
        (≤-reflexive (solve 5 (λ D q c K E → (D :- q) :* ((c :* con (ℤ+ 1)) :* (K :* E)) :+ c :* q :* K :* E
                                           := c :* K :* (D :* E)) refl D q c Kc (D ^ suc m)))))
    where
    open import Data.Integer.Base using () renaming (+_ to ℤ+)
    R = (series N (λ j → f (suc j)) ⊛ s) m
    first : ∣ f 0 * s (suc m) ∣ ≤ (c * 1#) * (Kc * D ^ suc m)
    first = abs-*-le (hf 0) (hs (suc m) NP.≤-refl)
    ih : (D - q) * ∣ R ∣ ≤ c * q * Kc * D ^ suc m
    ih = conv-bound N (λ j → f (suc j)) s (c * q) m (*-nonneg c≥0 q≥0)
      (λ j → subst (∣ f (suc j) ∣ ≤_) (sym (*-assoc c q (q ^ j))) (hf (suc j)))
      (λ i i≤m → hs i (NP.m≤n⇒m≤1+n i≤m))

  ----------------------------------------------------------------------
  -- Growth.

  module Growth (h b : Series) (C : Carrier) (C≥0 : 0# ≤ C) (T : ℕ) (q<D : q < D)
    (rec : ∀ m → suc m × h (suc m) ≡ (series (suc m) (λ j → b (suc j)) ⊛ h) m)
    (hb : ∀ j → ∣ b (suc j) ∣ ≤ C * q ^ suc j)
    (CT : C * q ≤ (T × 1#) * (D - q))
    (h0 : ∣ h 0 ∣ ≤ Kc)
    (base : ∀ k → suc k ℕ.< T → ∣ h (suc k) ∣ ≤ Kc * D ^ suc k) where

    private
      D-q>0 : 0# < D - q
      D-q>0 le = q<D (diff-nonpos⇒≤ le)

      step : ∀ m → (∀ i → i ℕ.≤ m → ∣ h i ∣ ≤ Kc * D ^ i) → ∣ h (suc m) ∣ ≤ Kc * D ^ suc m
      step m ih with T NP.≤? suc m
      ... | no T≰ = base m (NP.≰⇒> T≰)
      ... | yes T≤ = cancel-left (*-pos D-q>0 (×-pos m)) chain
        where
        n′ = suc m × 1#
        E = Kc * D ^ suc m
        conv : (D - q) * ∣ suc m × h (suc m) ∣ ≤ C * q * Kc * D ^ suc m
        conv = subst (λ t → (D - q) * ∣ t ∣ ≤ C * q * Kc * D ^ suc m) (sym (rec m))
          (conv-bound (suc m) (λ j → b (suc j)) h (C * q) m (*-nonneg C≥0 q≥0)
            (λ j → subst (∣ b (suc j) ∣ ≤_) (sym (*-assoc C q (q ^ j))) (hb j)) ih)
        chain : (D - q) * n′ * ∣ h (suc m) ∣ ≤ (D - q) * n′ * E
        chain = ≤-trans (≤-reflexive (*-assoc (D - q) n′ _))
          (≤-trans (*-mono-nonneg (<⇒≤ D-q>0) (abs-scale-ge (h (suc m)) (×-nonneg (suc m))))
          (≤-trans (≤-reflexive (cong (λ t → (D - q) * ∣ t ∣) (sym (×-one (suc m) (h (suc m))))))
          (≤-trans conv
          (≤-trans (≤-reflexive (*-assoc (C * q) Kc (D ^ suc m)))
          (≤-trans (rmono E≥0 CT)
          (≤-trans (rmono E≥0 (rmono (<⇒≤ D-q>0) (×-mono T≤)))
          (≤-reflexive (cong (_* E) (*-comm n′ (D - q))))))))))
          where
          E≥0 : 0# ≤ E
          E≥0 = *-nonneg K≥0 (pow-nonneg (suc m) D≥0)

      upto : ∀ k i → i ℕ.≤ k → ∣ h i ∣ ≤ Kc * D ^ i
      upto zero zero z≤n = subst (∣ h 0 ∣ ≤_) (sym (*-identityʳ Kc)) h0
      upto (suc k) i i≤ with NP.m≤n⇒m<n∨m≡n i≤
      ... | inj₁ i<sk = upto k i (NP.≤-pred i<sk)
      ... | inj₂ refl = step k (upto k)

    growth : ∀ k → ∣ h k ∣ ≤ Kc * D ^ k
    growth k = upto k k NP.≤-refl

------------------------------------------------------------------------
-- The two instances.

module Instances (h b : Series) (C q : Carrier) (C>0 : 0# < C) (q>0 : 0# < q)
  (rec : ∀ m → suc m × h (suc m) ≡ (series (suc m) (λ j → b (suc j)) ⊛ h) m)
  (hb : ∀ j → ∣ b (suc j) ∣ ≤ C * q ^ suc j)
  (h0 : h 0 ≡ 1#) where

  private
    q≥0 : 0# ≤ q
    q≥0 = <⇒≤ q>0
    C≥0 : 0# ≤ C
    C≥0 = <⇒≤ C>0
    h0≤1 : ∣ h 0 ∣ ≤ 1#
    h0≤1 = ≤-reflexive (trans (cong ∣_∣ h0) abs-1)

    up : ∀ {x} → 0# ≤ x → q ≤ q + x
    up {x} x≥0 = subst (_≤ q + x) (+-identityʳ q) (+-monoʳ-≤ q x≥0)

    strict : ∀ {x} → 0# < x → q < q + x
    strict {x} x>0 le = x>0 (subst₂ _≤_ (solve 2 (λ q x → q :+ x :+ :- q := x) refl q x) (-‿inverseʳ q) (+-monoˡ-≤ (- q) le))

    diff : ∀ x → (q + x) - q ≡ x
    diff x = solve 2 (λ q x → q :+ x :- q := x) refl q x

  -- |hₖ| ≤ (q + C·q)ᵏ.
  growth-coarse : ∀ k → ∣ h k ∣ ≤ (q + C * q) ^ k
  growth-coarse k = subst (∣ h k ∣ ≤_) (*-identityˡ _) (G.growth k)
    where
    Cq>0 = *-pos C>0 q>0
    module G = Convolution.Growth q (q + C * q) 1# q≥0 (up (<⇒≤ Cq>0)) 0≤1 h b C C≥0 1 (strict Cq>0) rec hb
      (≤-reflexive (sym (trans (cong ((1# + 0#) *_) (diff (C * q))) (trans (cong (_* (C * q)) (+-identityʳ 1#)) (*-identityˡ _)))))
      h0≤1 (λ { k (s≤s ()) })

  -- |hₖ| ≤ (1 + C)ᵀ·(q + ε)ᵏ when C·q ≤ T·ε.
  growth-fine : (ε : Carrier) → 0# < ε → (T : ℕ) → C * q ≤ (T × 1#) * ε → ∀ k → ∣ h k ∣ ≤ (1# + C) ^ T * (q + ε) ^ k
  growth-fine ε ε>0 T CT = G.growth
    where
    1+C≥1 : 1# ≤ 1# + C
    1+C≥1 = subst (_≤ 1# + C) (+-identityʳ 1#) (+-monoʳ-≤ 1# C≥0)
    Kc≥0 : 0# ≤ (1# + C) ^ T
    Kc≥0 = pow-nonneg T (≤-trans 0≤1 1+C≥1)
    base : ∀ k → suc k ℕ.< T → ∣ h (suc k) ∣ ≤ (1# + C) ^ T * (q + ε) ^ suc k
    base k lt = ≤-trans (growth-coarse (suc k))
      (subst (_≤ (1# + C) ^ T * (q + ε) ^ suc k)
        (trans (sym (pow-* (1# + C) q (suc k))) (cong (_^ suc k) (solve 2 (λ c q → (con (ℤ+ 1) :+ c) :* q := q :+ c :* q) refl C q)))
        (mul-mono (pow-nonneg (suc k) (≤-trans 0≤1 1+C≥1)) (pow-nonneg (suc k) q≥0)
          (pow-le-exp 1+C≥1 (NP.<⇒≤ lt)) (pow-mono (suc k) q≥0 (up (<⇒≤ ε>0)))))
      where open import Data.Integer.Base using () renaming (+_ to ℤ+)
    module G = Convolution.Growth q (q + ε) ((1# + C) ^ T) q≥0 (up (<⇒≤ ε>0)) Kc≥0 h b C C≥0 T (strict ε>0) rec hb
      (subst (λ t → C * q ≤ (T × 1#) * t) (sym (diff ε)) CT) (≤-trans h0≤1 (pow-ge1 T 1+C≥1)) base
