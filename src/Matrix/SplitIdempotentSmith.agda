{-# OPTIONS --safe --without-K #-}
-- Every idempotent integer matrix splits through ℤʳ.
--
-- If E · E = E over ℤ, there are i : n × r and p : r × n with p · i = I and i · p = E.
-- Proof. Smith form gives U · E · V = D with U, V invertible and D diagonal with pivots d₁, …, d_r followed by
-- zeros. With M = V⁻¹ · U⁻¹, idempotence of E gives D · M · D = D. The first diagonal entry of D · M · D is
-- d₁ · M₀₀ · d₁ = d₁, so the positive pivot d₁ is a unit, hence 1. Removing the first row and column of D and
-- of M preserves the equation, so by induction on the Smith form D = J · K and K · M · J = I, where
-- J, K are [[1, 0], [0, J′]] and [[1, 0], [0, K′]]. The off-diagonal entries of the first row and column of
-- K · M · J vanish because ρ · D′ = 0 and D′ · γ = 0 for the first row ρ and column γ of M. Finally put
-- i = U⁻¹ · J and p = K · V⁻¹.
-- Consequently the image of E is a free direct summand of ℤⁿ (see `Matrix.SplitIdempotent` for the absolute
-- equalizer and coequalizer that a splitting provides).
module Matrix.SplitIdempotentSmith where

open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible; inverse; left; right; Equivalent; left-factor; right-factor; left-invertible; right-invertible; certificate)
private R = CommutativeRing.semiring ZP.+-*-commutativeRing
open import Matrix.Base R
open import Matrix.Corner ZP.+-*-commutativeRing using (corner; corner-cong; corner-·)
import Relation.Binary.Reasoning.Setoid as SR

------------------------------------------------------------------------
-- Matrix equational reasoning

MS : ℕ → ℕ → Setoid _ _
MS m n = record
  { Carrier = Matrix m n ; _≈_ = _≋_
  ; isEquivalence = record { refl = ≋-refl ; sym = ≋-sym ; trans = ≋-trans } }

module Reas {m n : ℕ} = SR (MS m n)
open Reas

private
  tl : ∀ {m n} → Matrix (suc m) n → Matrix m n
  tl B i j = B (suc i) j

  tc : ∀ {m n} → Matrix m (suc n) → Matrix m n
  tc B i j = B i (suc j)

  sum-zeros : ∀ {k} (f : Fin k → ℤ) → (∀ l → f l ≡ + 0) → sum f ≡ + 0
  sum-zeros {k} f e = trans (sum-cong-≋ {k} e) (sum-zero k)

cong-ˡ : ∀ {m k n} {A A′ : Matrix m k} (B : Matrix k n) → A ≋ A′ → A · B ≋ A′ · B
cong-ˡ B e = ·-cong e ≋-refl

cong-ʳ : ∀ {m k n} (A : Matrix m k) {B B′ : Matrix k n} → B ≋ B′ → A · B ≋ A · B′
cong-ʳ A e = ·-cong {A = A} ≋-refl e

·-zeroˡ : ∀ {m k n} (A : Matrix k n) → O {m} {k} · A ≋ O
·-zeroˡ {k = k} A i j = sum-zeros {k} _ (λ l → ZP.*-zeroˡ (A l j))

------------------------------------------------------------------------
-- Products with a corner block

corner-·ˡ₀ : ∀ {m k n} x (A : Matrix m k) (B : Matrix (suc k) n) j → (corner x A · B) zero j ≡ x * B zero j
corner-·ˡ₀ {k = k} x A B j =
  trans (cong (λ t → x * B zero j + t) (sum-zeros {k} (λ l → + 0 * B (suc l) j) (λ l → ZP.*-zeroˡ (B (suc l) j)))) (ZP.+-identityʳ _)

corner-·ˡₛ : ∀ {m k n} x (A : Matrix m k) (B : Matrix (suc k) n) i j → (corner x A · B) (suc i) j ≡ (A · tl B) i j
corner-·ˡₛ x A B i j = trans (cong (λ t → t + sum (λ l → A i l * B (suc l) j)) (ZP.*-zeroˡ (B zero j))) (ZP.+-identityˡ _)

corner-·ʳ₀ : ∀ {m k n} y (A : Matrix k n) (B : Matrix m (suc k)) i → (B · corner y A) i zero ≡ B i zero * y
corner-·ʳ₀ {k = k} y A B i =
  trans (cong (λ t → B i zero * y + t) (sum-zeros {k} (λ l → B i (suc l) * + 0) (λ l → ZP.*-zeroʳ (B i (suc l))))) (ZP.+-identityʳ _)

corner-·ʳₛ : ∀ {m k n} y (A : Matrix k n) (B : Matrix m (suc k)) i j → (B · corner y A) i (suc j) ≡ (tc B · A) i j
corner-·ʳₛ y A B i j = trans (cong (λ t → t + sum (λ l → B i (suc l) * A l j)) (ZP.*-zeroʳ (B i zero))) (ZP.+-identityˡ _)

------------------------------------------------------------------------
-- A split of D along M: D = J · K and K · M · J = I.

Split : ∀ {m n} → Matrix m n → Matrix n m → Set
Split {m} {n} D M = ∃ λ r → ∃ λ (J : Matrix m r) → ∃ λ (K : Matrix r n) → (J · K ≋ D) × (K · M · J ≋ I)

-- A positive pivot d with d · x · d = d equals 1.
unit-pivot : ∀ d x → (+ suc d * x) * + suc d ≡ + suc d → d ≡ 0
unit-pivot d x h = NP.suc-injective (NP.m*n≡1⇒n≡1 ∣ x ∣ (suc d) (trans (sym (ZP.∣i*j∣≡∣i∣*∣j∣ x (+ suc d))) (cong ∣_∣ xa≡1)))
  where
  a : ℤ
  a = + suc d
  xa≡1 : x * a ≡ + 1
  xa≡1 = ZP.*-cancelˡ-≡ a _ _ (trans (sym (ZP.*-assoc a x a)) (trans h (sym (ZP.*-identityʳ a))))

module _ {m n : ℕ} (D′ : Matrix m n) (M : Matrix (suc n) (suc m)) where

  private
    C : Matrix (suc m) (suc n)
    C = corner (+ 1) D′

    M′ : Matrix n m
    M′ i j = M (suc i) (suc j)

    ρ : Matrix 1 m
    ρ _ l = M zero (suc l)

    γ : Matrix n 1
    γ p _ = M (suc p) zero

    CM-0 : ∀ j → (C · M) zero j ≡ M zero j
    CM-0 j = trans (corner-·ˡ₀ (+ 1) D′ M j) (ZP.*-identityˡ _)

  -- The lower block of an idempotent-like equation, and the first row and column of M.
  block : C · M · C ≋ C → D′ · M′ · D′ ≋ D′
  block H i j = trans (sym (sum-cong-≋ {m} (λ l → cong (λ t → t * D′ l j) (corner-·ˡₛ (+ 1) D′ M i (suc l)))))
    (trans (sym (corner-·ʳₛ (+ 1) D′ (C · M) (suc i) j)) (H (suc i) (suc j)))

  private
    corner-00 : C · M · C ≋ C → M zero zero ≡ + 1
    corner-00 H = trans (sym (trans (cong (λ t → t * + 1) (CM-0 zero)) (ZP.*-identityʳ _)))
      (trans (sym (corner-·ʳ₀ (+ 1) D′ (C · M) zero)) (H zero zero))

    hrow : C · M · C ≋ C → ρ · D′ ≋ O
    hrow H zero j = trans (sym (sum-cong-≋ {m} (λ l → cong (λ t → t * D′ l j) (CM-0 (suc l)))))
      (trans (sym (corner-·ʳₛ (+ 1) D′ (C · M) zero j)) (H zero (suc j)))

    hcol : C · M · C ≋ C → D′ · γ ≋ O
    hcol H i zero = trans (sym (ZP.*-identityʳ _))
      (trans (cong (λ t → t * + 1) (sym (corner-·ˡₛ (+ 1) D′ M i zero)))
        (trans (sym (corner-·ʳ₀ (+ 1) D′ (C · M) (suc i))) (H (suc i) zero)))

  pivot-one : C · M · C ≋ C → Split D′ M′ → Split C M
  pivot-one H (r′ , J′ , K′ , JK′ , KMJ′) = suc r′ , corner (+ 1) J′ , corner (+ 1) K′ , JK , KMJ
    where
    KM-0 : ∀ j → (corner (+ 1) K′ · M) zero j ≡ M zero j
    KM-0 j = trans (corner-·ˡ₀ (+ 1) K′ M j) (ZP.*-identityˡ _)

    -- ρ · J′ = 0, since ρ J′ = ρ J′ (K′ M′ J′) = (ρ D′) M′ J′.
    ρJ : ρ · J′ ≋ O
    ρJ = begin
      ρ · J′                       ≈⟨ ≋-sym (·-identityʳ _) ⟩
      (ρ · J′) · I                 ≈⟨ cong-ʳ (ρ · J′) (≋-sym KMJ′) ⟩
      (ρ · J′) · (K′ · M′ · J′)    ≈⟨ ≋-sym (·-assoc (ρ · J′) (K′ · M′) J′) ⟩
      ((ρ · J′) · (K′ · M′)) · J′  ≈⟨ cong-ˡ J′ (≋-sym (·-assoc (ρ · J′) K′ M′)) ⟩
      (((ρ · J′) · K′) · M′) · J′  ≈⟨ cong-ˡ J′ (cong-ˡ M′ ρJK) ⟩
      (O · M′) · J′                ≈⟨ cong-ˡ J′ (·-zeroˡ M′) ⟩
      O · J′                       ≈⟨ ·-zeroˡ J′ ⟩
      O                            ∎
      where
      ρJK : (ρ · J′) · K′ ≋ O
      ρJK = ≋-trans (·-assoc ρ J′ K′) (≋-trans (cong-ʳ ρ JK′) (hrow H))

    -- K′ · γ = 0, since K′ γ = (K′ M′ J′) K′ γ = K′ M′ (D′ γ).
    Kγ : K′ · γ ≋ O
    Kγ = begin
      K′ · γ                       ≈⟨ ≋-sym (·-identityˡ _) ⟩
      I · (K′ · γ)                 ≈⟨ cong-ˡ (K′ · γ) (≋-sym KMJ′) ⟩
      (K′ · M′ · J′) · (K′ · γ)    ≈⟨ ·-assoc (K′ · M′) J′ (K′ · γ) ⟩
      (K′ · M′) · (J′ · (K′ · γ))  ≈⟨ cong-ʳ (K′ · M′) JKγ ⟩
      (K′ · M′) · O                ≈⟨ ·-zeroʳ {n = 1} (K′ · M′) ⟩
      O                            ∎
      where
      JKγ : J′ · (K′ · γ) ≋ O
      JKγ = ≋-trans (≋-sym (·-assoc J′ K′ γ)) (≋-trans (cong-ˡ γ JK′) (hcol H))

    JK : corner (+ 1) J′ · corner (+ 1) K′ ≋ C
    JK = ≋-trans (corner-· (+ 1) (+ 1) J′ K′) (corner-cong refl JK′)

    KMJ : (corner (+ 1) K′ · M) · corner (+ 1) J′ ≋ I
    KMJ zero zero = trans (corner-·ʳ₀ (+ 1) J′ (corner (+ 1) K′ · M) zero)
      (trans (cong (λ t → t * + 1) (KM-0 zero)) (trans (ZP.*-identityʳ _) (corner-00 H)))
    KMJ zero (suc l) = trans (corner-·ʳₛ (+ 1) J′ (corner (+ 1) K′ · M) zero l)
      (trans (sum-cong-≋ {m} (λ q → cong (λ t → t * J′ q l) (KM-0 (suc q)))) (ρJ zero l))
    KMJ (suc k) zero = trans (corner-·ʳ₀ (+ 1) J′ (corner (+ 1) K′ · M) (suc k))
      (trans (cong (λ t → t * + 1) (trans (corner-·ˡₛ (+ 1) K′ M k zero) (Kγ k zero))) refl)
    KMJ (suc k) (suc l) = trans (corner-·ʳₛ (+ 1) J′ (corner (+ 1) K′ · M) (suc k) l)
      (trans (sum-cong-≋ {m} (λ q → cong (λ t → t * J′ q l) (corner-·ˡₛ (+ 1) K′ M k (suc q)))) (KMJ′ k l))

-- A pivot d with d · M₀₀ · d = d is 1; then `pivot-one` applies.
split-pivot : ∀ {m n} d (D′ : Matrix m n) (M : Matrix (suc n) (suc m)) →
  corner (+ suc d) D′ · M · corner (+ suc d) D′ ≋ corner (+ suc d) D′ →
  (∀ (M′ : Matrix n m) → D′ · M′ · D′ ≋ D′ → Split D′ M′) → Split (corner (+ suc d) D′) M
split-pivot {m} {n} d D′ M H IH = go d h00 H IH
  where
  h00 : (+ suc d * M zero zero) * + suc d ≡ + suc d
  h00 = trans (sym (trans (corner-·ʳ₀ (+ suc d) D′ (corner (+ suc d) D′ · M) zero)
                          (cong (λ t → t * + suc d) (corner-·ˡ₀ (+ suc d) D′ M zero)))) (H zero zero)
  go : ∀ d′ → (+ suc d′ * M zero zero) * + suc d′ ≡ + suc d′ →
    corner (+ suc d′) D′ · M · corner (+ suc d′) D′ ≋ corner (+ suc d′) D′ →
    (∀ (M′ : Matrix n m) → D′ · M′ · D′ ≋ D′ → Split D′ M′) → Split (corner (+ suc d′) D′) M
  go d′ h H′ IH′ = go′ d′ (unit-pivot d′ (M zero zero) h) H′ IH′
    where
    go′ : ∀ d″ → d″ ≡ 0 →
      corner (+ suc d″) D′ · M · corner (+ suc d″) D′ ≋ corner (+ suc d″) D′ →
      (∀ (M′ : Matrix n m) → D′ · M′ · D′ ≋ D′ → Split D′ M′) → Split (corner (+ suc d″) D′) M
    go′ .0 refl H″ IH″ = pivot-one D′ M H″ (IH″ (λ i j → M (suc i) (suc j)) (block D′ M H″))

split-smith : ∀ {m n} {D : Matrix m n} → Smith D → (M : Matrix n m) → D · M · D ≋ D → Split D M
split-smith (no-rows A) M h = 0 , (λ ()) , (λ ()) , (λ ()) , (λ ())
split-smith (no-cols A) M h = 0 , (λ _ ()) , (λ ()) , (λ _ ()) , (λ ())
split-smith (zeros A z) M h =
  0 , (λ _ ()) , (λ ()) , (λ i j → sym (z i j)) , (λ ())
split-smith {D = A} (pivot d D′ e div s) M h with split-pivot d D′ M hC (split-smith s)
  where
  hC : corner (+ suc d) D′ · M · corner (+ suc d) D′ ≋ corner (+ suc d) D′
  hC = ≋-trans (≋-trans (cong-ˡ (corner (+ suc d) D′) (cong-ˡ M (≋-sym e))) (cong-ʳ (A · M) (≋-sym e))) (≋-trans h e)
... | r , J , K , JK , KMJ = r , J , K , ≋-trans JK (≋-sym e) , KMJ
