{-# OPTIONS --safe --without-K #-}
-- Finite AM–GM over ℚ without division or roots: for x : Fin s → ℚ with xᵢ ≥ 0,
--   s^s · ∏ xᵢ ≤ (∑ xᵢ)^s.
-- Proof: choose a common denominator D with D·xᵢ = Nᵢ ∈ ℕ (`clear`), apply the
-- natural-number inequality `Algebra.AMGM.amgm` to N, and cancel the positive factor D^s.
module Algebra.RationalAMGM where

import Algebra.FinSum as FinSum
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; ↥_; ↧ₙ_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Rational.Unnormalised.Base as ℚᵘ using (mkℚᵘ; *≡*; *≤*)
import Data.Rational.Unnormalised.Properties as UP
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Function.Base using (_∘_)
open import Algebra.AMGM as AM using (amgm)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Algebra.Bundles using (Ring)
import Algebra.Properties.CommutativeMonoid.Sum QP.*-1-commutativeMonoid as ∏
open import Algebra.Properties.CommutativeMonoid.Sum QP.+-0-commutativeMonoid as ∑ using ()
open import Algebra.Properties.Semiring.Sum (Ring.semiring QP.+-*-ring) using (*-distribˡ-sum)
open import Arithmetic.IntegerRational using (ι; +-homo; *-homo; injective)

ν : ℕ → ℚ
ν n = ι (+ n)

ν-+ : ∀ m n → ν (m ℕ.+ n) ≡ ν m ℚ.+ ν n
ν-+ m n = trans (cong ι (ℤP.pos-+ m n)) (+-homo (+ m) (+ n))

ν-* : ∀ m n → ν (m ℕ.* n) ≡ ν m ℚ.* ν n
ν-* m n = trans (cong ι (ℤP.pos-* m n)) (*-homo (+ m) (+ n))

private
  unfold : ∀ z → ℚ.toℚᵘ (ι z) ℚᵘ.≃ mkℚᵘ z 0
  unfold z = QP.toℚᵘ-fromℚᵘ (mkℚᵘ z 0)

-- x · ↧x = ↥x.
den-clear-ℤ : ∀ x → x ℚ.* ν (↧ₙ x) ≡ ι (↥ x)
den-clear-ℤ x@record{} = QP.toℚᵘ-injective (UP.≃-trans (QP.toℚᵘ-homo-* x (ν (↧ₙ x)))
  (UP.≃-trans (UP.*-cong {ℚ.toℚᵘ x} UP.≃-refl (unfold (+ ↧ₙ x))) (UP.≃-trans mid (UP.≃-sym (unfold (↥ x))))))
  where
  mid : ℚ.toℚᵘ x ℚᵘ.* mkℚᵘ (+ ↧ₙ x) 0 ℚᵘ.≃ mkℚᵘ (↥ x) 0
  mid = *≡* (trans (ℤP.*-identityʳ (↥ x ℤ.* + ↧ₙ x)) (cong (↥ x ℤ.*_) (cong (λ k → + ℕ.suc (ℕ.pred k)) (sym (ℕP.*-identityʳ (↧ₙ x))))))

den-clear : ∀ x → 0ℚ ≤ x → Σ ℕ (λ a → x ℚ.* ν (↧ₙ x) ≡ ν a)
den-clear x@record{} 0≤x = ℤ.∣ ↥ x ∣ ,
  trans (den-clear-ℤ x) (cong ι (sym (ℤP.0≤i⇒+∣i∣≡i (ℤP.nonNegative⁻¹ (↥ x) {{nonNegative 0≤x}}))))

ι-mono : ∀ {x y} → x ℤ.≤ y → ι x ≤ ι y
ι-mono {x} {y} h = QP.toℚᵘ-cancel-≤ (UP.≤-respʳ-≃ (UP.≃-sym (unfold y)) (UP.≤-respˡ-≃ (UP.≃-sym (unfold x))
  (*≤* (subst₂ ℤ._≤_ (sym (ℤP.*-identityʳ x)) (sym (ℤP.*-identityʳ y)) h))))

ν-mono : ∀ {m n} → m ℕ.≤ n → ν m ≤ ν n
ν-mono m≤n = ι-mono (ℤ.+≤+ m≤n)

------------------------------------------------------------------------
-- Finite sums, products, powers in ℚ

qsum qprod : ∀ {s} → (Fin s → ℚ) → ℚ
qsum = ∑.sum
qprod = ∏.sum

qpow : ℚ → ℕ → ℚ
qpow x zero = 1ℚ
qpow x (suc n) = x ℚ.* qpow x n

ν-sum : ∀ {s} (N : Fin s → ℕ) → ν (AM.sum N) ≡ qsum (ν ∘ N)
ν-sum = FinSum.hom QP.+-0-monoid ν ν-+ refl

ν-prod : ∀ {s} (N : Fin s → ℕ) → ν (AM.prod N) ≡ qprod (ν ∘ N)
ν-prod = FinSum.hom QP.*-1-monoid ν ν-* refl

ν-pow : ∀ m k → ν (m ℕ.^ k) ≡ qpow (ν m) k
ν-pow m zero = refl
ν-pow m (suc k) = trans (ν-* m (m ℕ.^ k)) (cong (ν m ℚ.*_) (ν-pow m k))

qsum-scale : ∀ {s} c (x : Fin s → ℚ) → qsum (λ i → c ℚ.* x i) ≡ c ℚ.* qsum x
qsum-scale c x = sym (*-distribˡ-sum c x)

private
  swap : ∀ a b p q → a ℚ.* b ℚ.* (p ℚ.* q) ≡ a ℚ.* p ℚ.* (b ℚ.* q)
  swap = solve 4 (λ a b p q → a :* b :* (p :* q) := a :* p :* (b :* q)) refl
    where open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:=_; _:*_)

qprod-scale : ∀ {s} c (x : Fin s → ℚ) → qprod (λ i → c ℚ.* x i) ≡ qpow c s ℚ.* qprod x
qprod-scale {zero} c x = sym (QP.*-identityˡ 1ℚ)
qprod-scale {suc s} c x = trans (cong (c ℚ.* x zero ℚ.*_) (qprod-scale c (x ∘ suc))) (swap c (x zero) (qpow c s) (qprod (x ∘ suc)))

qpow-* : ∀ c y k → qpow (c ℚ.* y) k ≡ qpow c k ℚ.* qpow y k
qpow-* c y zero = sym (QP.*-identityˡ 1ℚ)
qpow-* c y (suc k) = trans (cong (c ℚ.* y ℚ.*_) (qpow-* c y k)) (swap c y (qpow c k) (qpow y k))

------------------------------------------------------------------------
-- A common denominator for finitely many nonnegative rationals

private
  Cleared : ∀ {s} → (Fin s → ℚ) → Set
  Cleared {s} x = Σ ℕ (λ D → Σ (Fin s → ℕ) (λ N → (1 ℕ.≤ D) × (∀ i → ν D ℚ.* x i ≡ ν (N i))))

  assoc-swap : ∀ d b x → d ℚ.* b ℚ.* x ≡ b ℚ.* (d ℚ.* x)
  assoc-swap = solve 3 (λ d b x → d :* b :* x := b :* (d :* x)) refl
    where open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:=_; _:*_)

  cons : ∀ {s} {A : Set} → A → (Fin s → A) → Fin (suc s) → A
  cons a f zero = a
  cons a f (suc i) = f i

  extend : ∀ {s} (x₀ : ℚ) (x : Fin s → ℚ) → 0ℚ ≤ x₀ → Cleared x → Cleared (cons x₀ x)
  extend {s} x₀ x 0≤x₀ (D , N , 1≤D , eq) with den-clear x₀ 0≤x₀
  ... | a , ea = D ℕ.* b , (cons (D ℕ.* a) (λ i → N i ℕ.* b)) , ℕP.*-mono-≤ 1≤D (ℕ.s≤s ℕ.z≤n) , eq′
    where
    b = ↧ₙ x₀
    eq′ : ∀ i → ν (D ℕ.* b) ℚ.* cons x₀ x i ≡ ν (cons (D ℕ.* a) (λ j → N j ℕ.* b) i)
    eq′ zero = trans (cong (ℚ._* x₀) (ν-* D b))
      (trans (QP.*-assoc (ν D) (ν b) x₀) (trans (cong (ν D ℚ.*_) (trans (QP.*-comm (ν b) x₀) ea)) (sym (ν-* D a))))
    eq′ (suc i) = trans (cong (ℚ._* x i) (ν-* D b))
      (trans (assoc-swap (ν D) (ν b) (x i)) (trans (cong (ν b ℚ.*_) (eq i)) (trans (QP.*-comm (ν b) (ν (N i))) (sym (ν-* (N i) b)))))

  cleared-cong : ∀ {s} {x y : Fin s → ℚ} → (∀ i → x i ≡ y i) → Cleared x → Cleared y
  cleared-cong h (D , N , p , eq) = D , N , p , λ i → trans (cong (ν D ℚ.*_) (sym (h i))) (eq i)

  eta : ∀ {s} (x : Fin (suc s) → ℚ) i → cons (x zero) (x ∘ suc) i ≡ x i
  eta x zero = refl
  eta x (suc i) = refl

clear : ∀ s (x : Fin s → ℚ) → (∀ i → 0ℚ ≤ x i) → Σ ℕ (λ D → Σ (Fin s → ℕ) (λ N → (1 ℕ.≤ D) × (∀ i → ν D ℚ.* x i ≡ ν (N i))))
clear zero x nn = 1 , (λ ()) , ℕ.s≤s ℕ.z≤n , (λ ())
clear (suc s) x nn = cleared-cong (eta x) (extend (x zero) (x ∘ suc) (nn zero) (clear s (x ∘ suc) (nn ∘ suc)))

qsum-cong : ∀ {s} {x y : Fin s → ℚ} → (∀ i → x i ≡ y i) → qsum x ≡ qsum y
qsum-cong = ∑.sum-cong-≗

qprod-cong : ∀ {s} {x y : Fin s → ℚ} → (∀ i → x i ≡ y i) → qprod x ≡ qprod y
qprod-cong = ∏.sum-cong-≗

qpow-pos : ∀ {c} → 0ℚ < c → ∀ k → 0ℚ < qpow c k
qpow-pos {c} 0<c zero = QP.positive⁻¹ 1ℚ
qpow-pos {c} 0<c (suc k) = QP.positive⁻¹ (c ℚ.* qpow c k)
  {{QP.pos*pos⇒pos c {{positive 0<c}} (qpow c k) {{positive (qpow-pos 0<c k)}}}}

qpow-nonneg : ∀ {c} → 0ℚ ≤ c → ∀ k → 0ℚ ≤ qpow c k
qpow-nonneg 0≤c zero = QP.nonNegative⁻¹ 1ℚ
qpow-nonneg {c} 0≤c (suc k) = QP.nonNegative⁻¹ (c ℚ.* qpow c k)
  {{QP.nonNeg*nonNeg⇒nonNeg c {{nonNegative 0≤c}} (qpow c k) {{nonNegative (qpow-nonneg 0≤c k)}}}}

private
  rearr : ∀ a d p → a ℚ.* (d ℚ.* p) ≡ d ℚ.* (a ℚ.* p)
  rearr = solve 3 (λ a d p → a :* (d :* p) := d :* (a :* p)) refl
    where open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:=_; _:*_)

-- Finite AM–GM over ℚ: s^s · ∏ xᵢ ≤ (∑ xᵢ)^s.
amgm-ℚ : ∀ s (x : Fin s → ℚ) → (∀ i → 0ℚ ≤ x i) → qpow (ν s) s ℚ.* qprod x ≤ qpow (qsum x) s
amgm-ℚ s x nn with clear s x nn
... | D , N , 1≤D , eq = QP.*-cancelˡ-≤-pos (qpow (ν D) s) {{positive (qpow-pos 0<νD s)}}
  (subst₂ _≤_ lhs rhs (ν-mono (amgm s N)))
  where
  0<νD : 0ℚ < ν D
  0<νD = QP.<-≤-trans (QP.positive⁻¹ 1ℚ) (ν-mono 1≤D)
  lhs : ν (s ℕ.^ s ℕ.* AM.prod N) ≡ qpow (ν D) s ℚ.* (qpow (ν s) s ℚ.* qprod x)
  lhs = trans (ν-* (s ℕ.^ s) (AM.prod N))
    (trans (cong₂ ℚ._*_ (ν-pow s s) (ν-prod N))
      (trans (cong (qpow (ν s) s ℚ.*_) (trans (qprod-cong (λ i → sym (eq i))) (qprod-scale (ν D) x)))
        (rearr (qpow (ν s) s) (qpow (ν D) s) (qprod x))))
  rhs : ν (AM.sum N ℕ.^ s) ≡ qpow (ν D) s ℚ.* qpow (qsum x) s
  rhs = trans (ν-pow (AM.sum N) s)
    (trans (cong (λ t → qpow t s) (trans (ν-sum N) (trans (qsum-cong (λ i → sym (eq i))) (qsum-scale (ν D) x))))
      (qpow-* (ν D) (qsum x) s))

qpow-mono : ∀ {x y} → 0ℚ ≤ x → x ≤ y → ∀ k → qpow x k ≤ qpow y k
qpow-mono 0≤x x≤y zero = QP.≤-refl
qpow-mono {x} {y} 0≤x x≤y (suc k) = QP.≤-trans
  (QP.*-monoʳ-≤-nonNeg (qpow x k) {{nonNegative (qpow-nonneg 0≤x k)}} x≤y)
  (QP.*-monoˡ-≤-nonNeg y {{nonNegative (QP.≤-trans 0≤x x≤y)}} (qpow-mono 0≤x x≤y k))
