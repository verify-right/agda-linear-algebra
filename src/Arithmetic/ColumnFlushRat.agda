{-# OPTIONS --safe --without-K #-}
-- Hyperplane avoidance over ℚ with integral rays and an explicit height bound.
--
-- Instance of `Arithmetic.ColumnFlush.avoid-bounded` with K = ℚ and scalar set S = ℤ, ι z = z/1, scalars σ i = i
-- for i = 0,…,n. Vectors stay integral: they move along rays v + s·w with s ∈ ℤ, 0 ≤ s ≤ n. Rational values of the
-- functionals ℓ_k are tested against 0 only. No dyadic structure is claimed: a rational witness is not a dyadic one.
--
-- Height bound (`avoid-ℚ`). Let h : V → ℕ satisfy h(v + s·w) ≤ h v + |s|·h w. If h v₀ ≤ B and every witness w of
-- nonzeroness has h w ≤ B, the vector found satisfies h v ≤ B·(1 + n·n) for n functionals. Each of the n ray
-- steps adds at most |s|·B ≤ n·B.
--
-- This is the choice step of Chen–Yuan (arXiv:2611.28474v2) Lemma 3.4 over ℚ with integral columns. The moment-curve
-- search of the full flushing lemma and the Schur-complement functionals are not formalized here.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤; *-monoˡ-≤; *-mono-≤; +-assoc; +-comm; +-identityʳ; ≤-reflexive; m≤n+m; m≤n⇒m≤1+n)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as Fin
import Data.Nat.Properties as Nat
open import Data.Fin.Properties using (toℕ<n)
open import Data.Rational.Base using (ℚ; mkℚ; ↥_; 0ℚ; 1ℚ; ≢-nonZero; 1/_) renaming (_*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary.Negation using (¬_)
open import Data.Nat.Coprimality using (1-coprimeTo) renaming (sym to coprime-sym)

module Arithmetic.ColumnFlushRat where

K = ℚP.+-*-commutativeRing

inverse : ∀ {x : ℚ} → ¬ (x ≡ 0ℚ) → Σ ℚ λ y → x *ℚ y ≡ 1ℚ
inverse {x} nz = (1/_ x {{≢-nonZero nz}}) , ℚP.*-inverseʳ x {{≢-nonZero nz}}

ι : ℤ → ℚ
ι z = mkℚ z 0 (coprime-sym (1-coprimeTo ∣ z ∣))

ι-injective : ∀ {z z′} → ι z ≡ ι z′ → z ≡ z′
ι-injective = cong ↥_

open import Arithmetic.ColumnFlush K ℚP._≟_ inverse

-- Scalars 0,…,n.
σ : ∀ n → Fin (suc n) → ℤ
σ n i = + toℕ i

σ-distinct : ∀ {V : Set} (ray : V → ℤ → V → V) n → Distinct ι ray (σ n)
σ-distinct ray n i j e = Fin.toℕ-injective (cong ∣_∣ (ι-injective e))

module _ {V : Set} (ray : V → ℤ → V → V) (h : V → ℕ)
         (h-ray : ∀ v s w → h (ray v s w) ≤ h v + ∣ s ∣ * h w) where

  -- Hyperplane avoidance over ℚ with integral rays.
  avoid-ℚ : ∀ n (B : ℕ) (v₀ : V) → h v₀ ≤ B → (f : Fin n → V → ℚ) → (∀ k → Affine ι ray (f k)) →
            (∀ k → Σ V λ w → h w ≤ B × ¬ (f k w ≡ 0ℚ)) →
            Σ V λ v → h v ≤ B + n * (n * B) × ∀ k → ¬ (f k v ≡ 0ℚ)
  avoid-ℚ n B v₀ h₀ f aff nz = avoid-bounded ι ray (λ w → h w ≤ B) Q mono n v₀ (≤-trans h₀ (≤-reflexive (sym (+-identityʳ B)))) f aff nz (σ n) (σ-distinct ray n) Qray
    where
      Q : ℕ → V → Set
      Q m v = h v ≤ B + m * (n * B)
      mono : ∀ m v → Q m v → Q (suc m) v
      mono m v q = ≤-trans q (+-mono-≤ ≤-refl (*-monoˡ-≤ (n * B) (Nat.n≤1+n m)))
      Qray : ∀ m v i w → Q m v → h w ≤ B → Q (suc m) (ray v (σ n i) w)
      Qray m v i w q hw = ≤-trans (h-ray v (σ n i) w) (≤-trans
        (+-mono-≤ q (*-mono-≤ (m≤n⇒m≤1+n-fin i) hw))
        (≤-reflexive (shuffle B (m * (n * B)) (n * B))))
        where
          m≤n⇒m≤1+n-fin : ∀ {n} (i : Fin (suc n)) → toℕ i ≤ n
          m≤n⇒m≤1+n-fin i = Nat.<⇒≤pred (toℕ<n i)
          shuffle : ∀ a b c → (a + b) + c ≡ a + (c + b)
          shuffle a b c = trans (+-assoc a b c) (cong (λ x → a + x) (+-comm b c))
