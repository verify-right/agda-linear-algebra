{-# OPTIONS --safe --without-K #-}
-- Integral elements form a subring, and integrality is transitive.
--
-- Notation of `Algebra.IntegralElement`: φ : R → B, `Span m` is the R-span of m₁, …, mₙ ∈ B, and z stabilises it
-- (`Stable m z`) if z·mₖ ∈ Span m for all k.
-- Results:
--   * `adjoin`: let z satisfy zᵈ + Σᵢ cᵢzⁱ = 0 with cᵢ ∈ B stabilising Span m. The products mₖzʲ (k < n, j < d)
--     span a module that contains Span m, is stabilised by z, and by every element that stabilises Span m;
--   * `gather`: finitely many elements, each integral over R, all stabilise one finitely generated span that
--     contains 1 (adjoin them one at a time to the span of 1);
--   * `integral-+`, `integral-*`, `integral-neg`, `integral-φ`: the integral elements form a subring;
--   * `integral-trans`: a root of a monic polynomial whose coefficients are integral over R is integral over R.
-- Each conclusion follows from `determinant-trick` applied to the span built by `gather`.
-- References: M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra, Addison-Wesley, 1969,
--   Proposition 5.1, Corollaries 5.2–5.4; Mathlib `IsIntegral.add`, `IsIntegral.mul`, `isIntegral_trans`
--   (Mathlib/RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean, 35ec9f9683d3b0b7779e3c3cad1eee404e19498b).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Algebra.IntegralClosure {a b ℓa ℓb} (R : CommutativeRing a ℓa) (B : CommutativeRing b ℓb)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier B)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing B) φ) where

import Level
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality as P
private
  module R = CommutativeRing R
open CommutativeRing B
open IsRingHomomorphism hom
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*)
open import Algebra.IntegralElement R B φ hom
open import Ring.IntegerSolver B using (solve; _:=_; _:+_; _:*_; :-_; _:-_; con)
open import Data.Integer.Base using (+_)

private
  ℓ′ = a Level.⊔ ℓb

-- A span that contains Span m and is stabilised by z and by everything that stabilises Span m.
record Adjoined {n} (m : Fin n → Carrier) (z : Carrier) : Set (b Level.⊔ ℓ′) where
  field
    size : ℕ
    gens : Fin size → Carrier
    contains : ∀ {y} → Span m y → Span gens y
    keeps : ∀ {w} → Stable m w → Stable gens w
    root : Stable gens z

private
  -- j = d − 1, or j comes from Fin (d − 1).
  top-view : ∀ {e} (j : Fin (suc e)) → (toℕ j P.≡ e) ⊎ Σ (Fin e) λ j′ → toℕ j P.≡ toℕ j′
  top-view {zero} Fin.zero = inj₁ P.refl
  top-view {suc e} Fin.zero = inj₂ (Fin.zero , P.refl)
  top-view {suc e} (Fin.suc j) with top-view j
  ... | inj₁ eq = inj₁ (P.cong suc eq)
  ... | inj₂ (j′ , eq) = inj₂ (Fin.suc j′ , P.cong suc eq)

adjoin : ∀ {n d} (m : Fin n → Carrier) (c : Fin d → Carrier) z → Root c z → (∀ i → Stable m (c i)) → Adjoined m z
adjoin {n} {zero} m c z rt _ = record
  { size = n ; gens = m ; contains = λ s → s ; keeps = λ s → s ; root = λ k → trivial }
  where
  -- 1 + 0 = 0, so every element is 0.
  trivial : ∀ {y} → Span m y
  trivial {y} = span-resp (sym (begin
    y ≈⟨ sym (*-identityˡ y) ⟩
    1# * y ≈⟨ *-congʳ (trans (sym (+-identityʳ 1#)) rt) ⟩
    0# * y ≈⟨ zeroˡ y ⟩
    0# ∎)) span-zero
adjoin {n} {suc e} m c z rt st = record
  { size = n ℕ.* suc e ; gens = m′ ; contains = contains ; keeps = keeps ; root = root }
  where
  m′ : Fin (n ℕ.* suc e) → Carrier
  m′ t = m (proj₁ (remQuot {n} (suc e) t)) * xpow z (toℕ (proj₂ (remQuot {n} (suc e) t)))

  gen′ : ∀ k j → Span m′ (m k * xpow z (toℕ j))
  gen′ k j = span-resp (reflexive (P.cong (λ p → m (proj₁ p) * xpow z (toℕ (proj₂ p))) (FP.remQuot-combine k j)))
    (span-gen (combine k j))

  lift : ∀ (j : Fin (suc e)) {y} → Span m y → Span m′ (y * xpow z (toℕ j))
  lift j {y} (c′ , h) = span-resp (begin
    sum {n} (λ l → φ (c′ l) * (m l * xpow z (toℕ j))) ≈⟨ sum-cong-≋ {n} (λ l → sym (*-assoc _ _ _)) ⟩
    sum {n} (λ l → φ (c′ l) * m l * xpow z (toℕ j)) ≈⟨ sym (*-distribʳ-sum {n} _ _) ⟩
    sum {n} (λ l → φ (c′ l) * m l) * xpow z (toℕ j) ≈⟨ *-congʳ (sym h) ⟩
    y * xpow z (toℕ j) ∎) (span-sum _ (λ l → span-φ (c′ l) (gen′ l j)))

  contains : ∀ {y} → Span m y → Span m′ y
  contains s = span-resp (*-identityʳ _) (lift Fin.zero s)

  keeps : ∀ {w} → Stable m w → Stable m′ w
  keeps {w} sw t = span-resp (*-assoc _ _ _) (lift (proj₂ (remQuot {n} (suc e) t)) (sw (proj₁ (remQuot {n} (suc e) t))))

  top : xpow z (suc e) ≈ - sum {suc e} (λ i → c i * xpow z (toℕ i))
  top = begin
    xpow z (suc e) ≈⟨ solve 2 (λ p h → p := (p :+ h) :- h) refl _ (hval c z) ⟩
    (xpow z (suc e) + hval c z) - hval c z ≈⟨ +-cong rt (-‿cong (hval-sum c z)) ⟩
    0# - sum {suc e} (λ i → c i * xpow z (toℕ i)) ≈⟨ +-identityˡ _ ⟩
    - sum {suc e} (λ i → c i * xpow z (toℕ i)) ∎

  step : ∀ k (j : Fin (suc e)) → Span m′ (z * (m k * xpow z (toℕ j)))
  step k j with top-view j
  ... | inj₂ (j′ , eq) = span-resp (begin
          m k * (z * xpow z (toℕ j′)) ≈⟨ x∙yz≈y∙xz _ _ _ ⟩
          z * (m k * xpow z (toℕ j′)) ≈⟨ reflexive (P.cong (λ i → z * (m k * xpow z i)) (P.sym eq)) ⟩
          z * (m k * xpow z (toℕ j)) ∎) (gen′ k (Fin.suc j′))
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
  ... | inj₁ eq = span-resp (begin
          - sum {suc e} (λ i → c i * m k * xpow z (toℕ i)) ≈⟨ -‿cong (sum-cong-≋ {suc e} (λ i → x∙yz≈xz∙y′ (c i) (m k) (xpow z (toℕ i)))) ⟩
          - sum {suc e} (λ i → c i * xpow z (toℕ i) * m k) ≈⟨ -‿cong (sym (*-distribʳ-sum {suc e} (m k) (λ i → c i * xpow z (toℕ i)))) ⟩
          - (sum {suc e} (λ i → c i * xpow z (toℕ i)) * m k) ≈⟨ -‿distribˡ-* _ _ ⟩
          (- sum {suc e} (λ i → c i * xpow z (toℕ i))) * m k ≈⟨ *-congʳ (sym top) ⟩
          xpow z (suc e) * m k ≈⟨ *-comm _ _ ⟩
          m k * (z * xpow z e) ≈⟨ x∙yz≈y∙xz _ _ _ ⟩
          z * (m k * xpow z e) ≈⟨ reflexive (P.cong (λ i → z * (m k * xpow z i)) (P.sym eq)) ⟩
          z * (m k * xpow z (toℕ j)) ∎)
        (span-neg (span-sum _ (λ i → lift i (st i k))))
    where
    open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
    x∙yz≈xz∙y′ : ∀ p q r → p * q * r ≈ p * r * q
    x∙yz≈xz∙y′ p q r = solve 3 (λ p q r → p :* q :* r := p :* r :* q) refl p q r

  root : Stable m′ z
  root t = step (proj₁ (remQuot {n} (suc e) t)) (proj₂ (remQuot {n} (suc e) t))

-- Integral elements can be adjoined to any span.
adjoin-integral : ∀ {n} (m : Fin n → Carrier) {z} → Integral z → Adjoined m z
adjoin-integral m (d , c , rt) = adjoin m (φ ∘ c) _ rt (λ i → stable-φ (c i))

------------------------------------------------------------------------
-- One span for finitely many integral elements

record Gathered {d} (c : Fin d → Carrier) : Set (b Level.⊔ ℓ′) where
  field
    size : ℕ
    gens : Fin size → Carrier
    one∈ : Span gens 1#
    stable : ∀ i → Stable gens (c i)

gather : ∀ {d} (c : Fin d → Carrier) → (∀ i → Integral (c i)) → Gathered c
gather {zero} c h = record { size = 1 ; gens = λ _ → 1# ; one∈ = span-gen {m = λ (_ : Fin 1) → 1#} Fin.zero ; stable = λ () }
gather {suc d} c h = record
  { size = A.size ; gens = A.gens ; one∈ = A.contains G.one∈
  ; stable = λ { Fin.zero → A.root ; (Fin.suc i) → A.keeps (G.stable i) } }
  where
  module G = Gathered (gather (c ∘ Fin.suc) (h ∘ Fin.suc))
  module A = Adjoined (adjoin-integral G.gens (h Fin.zero))

-- The determinant trick, with 1 in the span.
stable-integral : ∀ {n} (m : Fin n → Carrier) {z} → Stable m z → Span m 1# → Integral z
stable-integral m st (c , h) = determinant-trick m st (φ ∘ c) h

------------------------------------------------------------------------
-- The integral elements form a subring

private
  pair : Carrier → Carrier → Fin 2 → Carrier
  pair x y Fin.zero = x
  pair x y (Fin.suc _) = y

  pair-int : ∀ {x y} → Integral x → Integral y → ∀ i → Integral (pair x y i)
  pair-int ix iy Fin.zero = ix
  pair-int ix iy (Fin.suc _) = iy

integral-+ : ∀ {x y} → Integral x → Integral y → Integral (x + y)
integral-+ {x} {y} ix iy = stable-integral G.gens (stable-+ (G.stable Fin.zero) (G.stable (Fin.suc Fin.zero))) G.one∈
  where module G = Gathered (gather (pair x y) (pair-int ix iy))

integral-* : ∀ {x y} → Integral x → Integral y → Integral (x * y)
integral-* {x} {y} ix iy = stable-integral G.gens (stable-* (G.stable Fin.zero) (G.stable (Fin.suc Fin.zero))) G.one∈
  where module G = Gathered (gather (pair x y) (pair-int ix iy))

integral-φ : ∀ r → Integral (φ r)
integral-φ r = stable-integral (λ (_ : Fin 1) → 1#) (stable-φ r) (span-gen {m = λ (_ : Fin 1) → 1#} Fin.zero)

integral-resp : ∀ {u v} → u ≈ v → Integral u → Integral v
integral-resp {u} {v} e iu = stable-integral G.gens (λ k → span-resp (*-congʳ e) (G.stable Fin.zero k)) G.one∈
  where module G = Gathered (gather (λ (_ : Fin 1) → u) (λ _ → iu))

integral-neg : ∀ {x} → Integral x → Integral (- x)
integral-neg {x} ix = integral-resp (trans (*-congʳ (trans (-‿homo R.1#) (-‿cong 1#-homo)))
  (solve 1 (λ t → (:- con (+ 1)) :* t := :- t) refl x)) (integral-* (integral-φ (R.- R.1#)) ix)

------------------------------------------------------------------------
-- Transitivity

-- A root of zᵈ + Σ cᵢzⁱ, with every cᵢ integral over R, is integral over R.
integral-trans : ∀ {d} (c : Fin d → Carrier) z → Root c z → (∀ i → Integral (c i)) → Integral z
integral-trans c z rt h = stable-integral A.gens A.root (A.contains G.one∈)
  where
  module G = Gathered (gather c h)
  module A = Adjoined (adjoin G.gens c z rt G.stable)
