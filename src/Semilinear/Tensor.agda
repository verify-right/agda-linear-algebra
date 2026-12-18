{-# OPTIONS --safe --without-K #-}
-- Tensor products and direct sums of semilinear maps.
--
-- For a ring endomorphism σ, applied entrywise to matrices:
--   * σ(A ⊗ B) = σ(A) ⊗ σ(B)                       (`σM-⊗`),
--   * σ(A ⊕ B) = σ(A) ⊕ σ(B)                       (`σM-⊕`),
-- so the iterates of a tensor product and of a direct sum are the tensor
-- product and the direct sum of the iterates:
--   * (A ⊗ B)ₙ = Aₙ ⊗ Bₙ                            (`pow-⊗`),
--   * (A ⊕ B)ₙ = Aₙ ⊕ Bₙ                            (`pow-⊕`).
-- Hence F_{A⊗B} = F_A ⊗ F_B and F_{A⊕B} = F_A ⊕ F_B are compatible with
-- iteration: the semilinear structure is monoidal for ⊗ and additive for ⊕.
-- The block sum A ⊕ B is defined here; `Matrix.Kronecker` supplies ⊗ and
-- the mixed product law.
-- Reference: N. Bourbaki, Algebra I, Ch. II, §3 (tensor products and
--   direct sums of modules and their matrices).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Semilinear.Tensor {c ℓ} (R : CommutativeRing c ℓ)
  (σ : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing R) σ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; combine; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
import Relation.Binary.PropositionalEquality as P
open CommutativeRing R
open IsRingHomomorphism hom using (*-homo; +-homo; 0#-homo) renaming (⟦⟧-cong to σ-cong)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-trans; ≋-sym)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; entry; by-pairs; mixed-product; sum-↑)
open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero; I; ·-cong)
open import Semilinear.Matrix R σ hom using (σM; σM-·; pow)

private
  variable m n p q : ℕ

------------------------------------------------------------------------
-- Tensor products.

σM-⊗ : (A : Matrix m n) (B : Matrix p q) → σM (A ⊗ B) ≋ σM A ⊗ σM B
σM-⊗ {m} {n} {p} {q} A B = by-pairs {m} {n} {p} {q} λ i j k l → begin
  σ ((A ⊗ B) (combine i k) (combine j l))
    ≈⟨ σ-cong (reflexive (entry A B i j k l)) ⟩
  σ (A i j * B k l)
    ≈⟨ *-homo (A i j) (B k l) ⟩
  σ (A i j) * σ (B k l)
    ≈⟨ reflexive (entry (σM A) (σM B) i j k l) ⟨
  (σM A ⊗ σM B) (combine i k) (combine j l)  ∎

pow-⊗ : (A : Matrix n n) (B : Matrix q q) (t : ℕ) → pow (A ⊗ B) t ≋ pow A t ⊗ pow B t
pow-⊗ {n} {q} A B zero = ≋-sym (identity-⊗)
  where
  open import Matrix.Kronecker commutativeSemiring using (identity)
  identity-⊗ = identity {n} {q}
pow-⊗ A B (suc t) = ≋-trans
  (Matrix.Base.·-cong semiring (≋-refl {A = A ⊗ B}) (≋-trans (σM-cong′ (pow-⊗ A B t)) (σM-⊗ (pow A t) (pow B t))))
  (mixed-product A B (σM (pow A t)) (σM (pow B t)))
  where
  import Matrix.Base
  σM-cong′ : ∀ {m n} {X Y : Matrix m n} → X ≋ Y → σM X ≋ σM Y
  σM-cong′ e i j = σ-cong (e i j)

------------------------------------------------------------------------
-- Direct sums (block diagonal matrices).

infixl 7 _⊕_
_⊕_ : Matrix m n → Matrix p q → Matrix (m ℕ.+ p) (n ℕ.+ q)
(_⊕_ {m} {n} A B) x y with splitAt m x | splitAt n y
... | inj₁ i | inj₁ j = A i j
... | inj₂ k | inj₂ l = B k l
... | _ | _ = 0#

-- Entries of the four blocks.
⊕-11 : (A : Matrix m n) (B : Matrix p q) (i : Fin m) (j : Fin n) → (A ⊕ B) (i ↑ˡ p) (j ↑ˡ q) P.≡ A i j
⊕-11 {m} {n} {p} {q} A B i j rewrite splitAt-↑ˡ m i p | splitAt-↑ˡ n j q = P.refl

⊕-22 : (A : Matrix m n) (B : Matrix p q) (k : Fin p) (l : Fin q) → (A ⊕ B) (m ↑ʳ k) (n ↑ʳ l) P.≡ B k l
⊕-22 {m} {n} {p} {q} A B k l rewrite splitAt-↑ʳ m p k | splitAt-↑ʳ n q l = P.refl

⊕-12 : (A : Matrix m n) (B : Matrix p q) (i : Fin m) (l : Fin q) → (A ⊕ B) (i ↑ˡ p) (n ↑ʳ l) P.≡ 0#
⊕-12 {m} {n} {p} {q} A B i l rewrite splitAt-↑ˡ m i p | splitAt-↑ʳ n q l = P.refl

⊕-21 : (A : Matrix m n) (B : Matrix p q) (k : Fin p) (j : Fin n) → (A ⊕ B) (m ↑ʳ k) (j ↑ˡ q) P.≡ 0#
⊕-21 {m} {n} {p} {q} A B k j rewrite splitAt-↑ʳ m p k | splitAt-↑ˡ n j q = P.refl

σM-⊕ : (A : Matrix m n) (B : Matrix p q) → σM (A ⊕ B) ≋ σM A ⊕ σM B
σM-⊕ {m} {n} {p} {q} A B x y with splitAt m x | splitAt n y
... | inj₁ i | inj₁ j = refl
... | inj₂ k | inj₂ l = refl
... | inj₁ i | inj₂ l = 0#-homo
... | inj₂ k | inj₁ j = 0#-homo

-- Every index of Fin (m + p) is of one of the two forms.
split-elim : ∀ {r} m {p} (P′ : Fin (m ℕ.+ p) → Set r) →
  (∀ i → P′ (i ↑ˡ p)) → (∀ k → P′ (m ↑ʳ k)) → ∀ x → P′ x
split-elim zero P′ f g x = g x
split-elim (suc m) P′ f g Fin.zero = f Fin.zero
split-elim (suc m) {p} P′ f g (Fin.suc x) =
  split-elim m (λ z → P′ (Fin.suc z)) (λ i → f (Fin.suc i)) (λ k → g k) x

⊕-· : ∀ {k r} (A : Matrix m n) (B : Matrix p q) (C : Matrix n k) (D : Matrix q r) →
  (A ⊕ B) · (C ⊕ D) ≋ (A · C) ⊕ (B · D)
⊕-· {m} {n} {p} {q} {k} {r} A B C D =
  split-elim m (λ x → ∀ y → ((A ⊕ B) · (C ⊕ D)) x y ≈ ((A · C) ⊕ (B · D)) x y) row₁ row₂
  where
  -- A row of the top block: the second block contributes zeros.
  row₁ : ∀ i y → ((A ⊕ B) · (C ⊕ D)) (i ↑ˡ p) y ≈ ((A · C) ⊕ (B · D)) (i ↑ˡ p) y
  row₁ i = split-elim k (λ y → ((A ⊕ B) · (C ⊕ D)) (i ↑ˡ p) y ≈ ((A · C) ⊕ (B · D)) (i ↑ˡ p) y) diag off
    where
    diag : ∀ j → ((A ⊕ B) · (C ⊕ D)) (i ↑ˡ p) (j ↑ˡ r) ≈ ((A · C) ⊕ (B · D)) (i ↑ˡ p) (j ↑ˡ r)
    diag j = begin
      sum (λ z → (A ⊕ B) (i ↑ˡ p) z * (C ⊕ D) z (j ↑ˡ r))
        ≈⟨ sum-↑ n _ ⟩
      sum {n} (λ s → (A ⊕ B) (i ↑ˡ p) (s ↑ˡ q) * (C ⊕ D) (s ↑ˡ q) (j ↑ˡ r))
        + sum {q} (λ t → (A ⊕ B) (i ↑ˡ p) (n ↑ʳ t) * (C ⊕ D) (n ↑ʳ t) (j ↑ˡ r))
        ≈⟨ +-cong (sum-cong-≋ {n} λ s → reflexive (P.cong₂ _*_ (⊕-11 A B i s) (⊕-11 C D s j)))
                  (trans (sum-cong-≋ {q} λ t → trans (*-congʳ (reflexive (⊕-12 A B i t))) (zeroˡ _)) (sum-zero q)) ⟩
      sum {n} (λ s → A i s * C s j) + 0#
        ≈⟨ +-identityʳ _ ⟩
      (A · C) i j
        ≈⟨ reflexive (⊕-11 (A · C) (B · D) i j) ⟨
      ((A · C) ⊕ (B · D)) (i ↑ˡ p) (j ↑ˡ r)  ∎
    off : ∀ l → ((A ⊕ B) · (C ⊕ D)) (i ↑ˡ p) (k ↑ʳ l) ≈ ((A · C) ⊕ (B · D)) (i ↑ˡ p) (k ↑ʳ l)
    off l = begin
      sum (λ z → (A ⊕ B) (i ↑ˡ p) z * (C ⊕ D) z (k ↑ʳ l))
        ≈⟨ sum-↑ n _ ⟩
      sum {n} (λ s → (A ⊕ B) (i ↑ˡ p) (s ↑ˡ q) * (C ⊕ D) (s ↑ˡ q) (k ↑ʳ l))
        + sum {q} (λ t → (A ⊕ B) (i ↑ˡ p) (n ↑ʳ t) * (C ⊕ D) (n ↑ʳ t) (k ↑ʳ l))
        ≈⟨ +-cong (trans (sum-cong-≋ {n} λ s → trans (*-congˡ (reflexive (⊕-12 C D s l))) (zeroʳ _)) (sum-zero n))
                  (trans (sum-cong-≋ {q} λ t → trans (*-congʳ (reflexive (⊕-12 A B i t))) (zeroˡ _)) (sum-zero q)) ⟩
      0# + 0#
        ≈⟨ +-identityʳ 0# ⟩
      0#
        ≈⟨ reflexive (⊕-12 (A · C) (B · D) i l) ⟨
      ((A · C) ⊕ (B · D)) (i ↑ˡ p) (k ↑ʳ l)  ∎
  -- A row of the bottom block.
  row₂ : ∀ x y → ((A ⊕ B) · (C ⊕ D)) (m ↑ʳ x) y ≈ ((A · C) ⊕ (B · D)) (m ↑ʳ x) y
  row₂ x = split-elim k (λ y → ((A ⊕ B) · (C ⊕ D)) (m ↑ʳ x) y ≈ ((A · C) ⊕ (B · D)) (m ↑ʳ x) y) off diag
    where
    off : ∀ j → ((A ⊕ B) · (C ⊕ D)) (m ↑ʳ x) (j ↑ˡ r) ≈ ((A · C) ⊕ (B · D)) (m ↑ʳ x) (j ↑ˡ r)
    off j = begin
      sum (λ z → (A ⊕ B) (m ↑ʳ x) z * (C ⊕ D) z (j ↑ˡ r))
        ≈⟨ sum-↑ n _ ⟩
      sum {n} (λ s → (A ⊕ B) (m ↑ʳ x) (s ↑ˡ q) * (C ⊕ D) (s ↑ˡ q) (j ↑ˡ r))
        + sum {q} (λ t → (A ⊕ B) (m ↑ʳ x) (n ↑ʳ t) * (C ⊕ D) (n ↑ʳ t) (j ↑ˡ r))
        ≈⟨ +-cong (trans (sum-cong-≋ {n} λ s → trans (*-congʳ (reflexive (⊕-21 A B x s))) (zeroˡ _)) (sum-zero n))
                  (trans (sum-cong-≋ {q} λ t → trans (*-congˡ (reflexive (⊕-21 C D t j))) (zeroʳ _)) (sum-zero q)) ⟩
      0# + 0#
        ≈⟨ +-identityʳ 0# ⟩
      0#
        ≈⟨ reflexive (⊕-21 (A · C) (B · D) x j) ⟨
      ((A · C) ⊕ (B · D)) (m ↑ʳ x) (j ↑ˡ r)  ∎
    diag : ∀ l → ((A ⊕ B) · (C ⊕ D)) (m ↑ʳ x) (k ↑ʳ l) ≈ ((A · C) ⊕ (B · D)) (m ↑ʳ x) (k ↑ʳ l)
    diag l = begin
      sum (λ z → (A ⊕ B) (m ↑ʳ x) z * (C ⊕ D) z (k ↑ʳ l))
        ≈⟨ sum-↑ n _ ⟩
      sum {n} (λ s → (A ⊕ B) (m ↑ʳ x) (s ↑ˡ q) * (C ⊕ D) (s ↑ˡ q) (k ↑ʳ l))
        + sum {q} (λ t → (A ⊕ B) (m ↑ʳ x) (n ↑ʳ t) * (C ⊕ D) (n ↑ʳ t) (k ↑ʳ l))
        ≈⟨ +-cong (trans (sum-cong-≋ {n} λ s → trans (*-congʳ (reflexive (⊕-21 A B x s))) (zeroˡ _)) (sum-zero n))
                  (sum-cong-≋ {q} λ t → reflexive (P.cong₂ _*_ (⊕-22 A B x t) (⊕-22 C D t l))) ⟩
      0# + sum {q} (λ t → B x t * D t l)
        ≈⟨ +-identityˡ _ ⟩
      (B · D) x l
        ≈⟨ reflexive (⊕-22 (A · C) (B · D) x l) ⟨
      ((A · C) ⊕ (B · D)) (m ↑ʳ x) (k ↑ʳ l)  ∎

-- Entries of the identity on the two index blocks.
I-↑ˡ↑ˡ : ∀ {m p} (i j : Fin m) → I {m ℕ.+ p} (i ↑ˡ p) (j ↑ˡ p) ≈ I i j
I-↑ˡ↑ˡ Fin.zero Fin.zero = refl
I-↑ˡ↑ˡ Fin.zero (Fin.suc j) = refl
I-↑ˡ↑ˡ (Fin.suc i) Fin.zero = refl
I-↑ˡ↑ˡ (Fin.suc i) (Fin.suc j) = I-↑ˡ↑ˡ i j

I-↑ˡ↑ʳ : ∀ {m p} (i : Fin m) (l : Fin p) → I {m ℕ.+ p} (i ↑ˡ p) (m ↑ʳ l) ≈ 0#
I-↑ˡ↑ʳ {suc m} Fin.zero l = refl
I-↑ˡ↑ʳ {suc m} (Fin.suc i) l = I-↑ˡ↑ʳ i l

I-↑ʳ↑ˡ : ∀ {m p} (x : Fin p) (j : Fin m) → I {m ℕ.+ p} (m ↑ʳ x) (j ↑ˡ p) ≈ 0#
I-↑ʳ↑ˡ {suc m} x Fin.zero = refl
I-↑ʳ↑ˡ {suc m} x (Fin.suc j) = I-↑ʳ↑ˡ x j

I-↑ʳ↑ʳ : ∀ {m p} (x l : Fin p) → I {m ℕ.+ p} (m ↑ʳ x) (m ↑ʳ l) ≈ I x l
I-↑ʳ↑ʳ {zero} x l = refl
I-↑ʳ↑ʳ {suc m} x l = I-↑ʳ↑ʳ {m} x l

-- I ⊕ I = I, so the direct sum of identity iterates is the identity.
⊕-I : ∀ {m p} → I {m} ⊕ I {p} ≋ I
⊕-I {m} {p} = split-elim m (λ x → ∀ y → (I {m} ⊕ I {p}) x y ≈ I x y) row₁ row₂
  where
  row₁ : ∀ i y → (I {m} ⊕ I {p}) (i ↑ˡ p) y ≈ I (i ↑ˡ p) y
  row₁ i = split-elim m (λ y → (I {m} ⊕ I {p}) (i ↑ˡ p) y ≈ I (i ↑ˡ p) y)
    (λ j → trans (reflexive (⊕-11 (I {m}) (I {p}) i j)) (sym (I-↑ˡ↑ˡ {m} {p} i j)))
    (λ l → trans (reflexive (⊕-12 (I {m}) (I {p}) i l)) (sym (I-↑ˡ↑ʳ {m} {p} i l)))
  row₂ : ∀ x y → (I {m} ⊕ I {p}) (m ↑ʳ x) y ≈ I (m ↑ʳ x) y
  row₂ x = split-elim m (λ y → (I {m} ⊕ I {p}) (m ↑ʳ x) y ≈ I (m ↑ʳ x) y)
    (λ j → trans (reflexive (⊕-21 (I {m}) (I {p}) x j)) (sym (I-↑ʳ↑ˡ {m} x j)))
    (λ l → trans (reflexive (⊕-22 (I {m}) (I {p}) x l)) (sym (I-↑ʳ↑ʳ {m} x l)))

pow-⊕ : ∀ {n q} (A : Matrix n n) (B : Matrix q q) (t : ℕ) → pow (A ⊕ B) t ≋ pow A t ⊕ pow B t
pow-⊕ {n} {q} A B zero = ≋-sym (⊕-I {n} {q})
pow-⊕ A B (suc t) = ≋-trans
  (·-cong (≋-refl {A = A ⊕ B}) (≋-trans (σM-cong₂ (pow-⊕ A B t)) (σM-⊕ (pow A t) (pow B t))))
  (⊕-· A B (σM (pow A t)) (σM (pow B t)))
  where
  σM-cong₂ : ∀ {m n} {X Y : Matrix m n} → X ≋ Y → σM X ≋ σM Y
  σM-cong₂ e i j = σ-cong (e i j)
