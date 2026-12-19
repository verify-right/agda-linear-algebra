{-# OPTIONS --safe --without-K #-}
-- Block matrices by concatenation, and their products.
--
-- `vcat A B` stacks A over B; `hcat A B` places A beside B. Index sets are
-- Fin (p + q), split by `splitAt`. Products satisfy
--   (vcat A B)·C ≋ vcat (A·C) (B·C),   D·(hcat A B) ≋ hcat (D·A) (D·B),
--   (hcat A B)·(vcat C D) ≋ A·C + B·D,
-- the three rules from which every block product is computed.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (Semiring)
module Matrix.BlockCat {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _+_; _*_; 0#; refl; sym; trans; +-cong; +-identityʳ; zeroˡ)
open import Matrix.Base R using (Matrix; sum; sum-cong-≋; sum-zero; _·_; _≋_)
open import Freyd.Cokernel R using (sum-split)
open import Freyd.Presentation R using (_⊞_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt; join)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
import Relation.Binary.PropositionalEquality as P

-- Case analysis on an index of Fin (p + q).
fin-cases : ∀ {a} p q (P′ : Fin (p ℕ.+ q) → Set a) → (∀ m → P′ (m ↑ˡ q)) → (∀ m → P′ (p ↑ʳ m)) → ∀ l → P′ l
fin-cases p q P′ hl hr l = P.subst P′ (FP.join-splitAt p q l) (go (splitAt p l))
  where
  go : ∀ s → P′ (join p q s)
  go (inj₁ m) = hl m
  go (inj₂ m) = hr m

vcat : ∀ {p q n} → Matrix p n → Matrix q n → Matrix (p ℕ.+ q) n
vcat {p} A B i j = [ (λ k → A k j) , (λ k → B k j) ] (splitAt p i)

hcat : ∀ {m p q} → Matrix m p → Matrix m q → Matrix m (p ℕ.+ q)
hcat {p = p} A B i l = [ (λ k → A i k) , (λ k → B i k) ] (splitAt p l)

vcat-↑ˡ : ∀ {p q n} (A : Matrix p n) (B : Matrix q n) i j → vcat A B (i ↑ˡ q) j P.≡ A i j
vcat-↑ˡ {p} {q} A B i j rewrite FP.splitAt-↑ˡ p i q = P.refl

vcat-↑ʳ : ∀ {p q n} (A : Matrix p n) (B : Matrix q n) i j → vcat A B (p ↑ʳ i) j P.≡ B i j
vcat-↑ʳ {p} {q} A B i j rewrite FP.splitAt-↑ʳ p q i = P.refl

hcat-↑ˡ : ∀ {m p q} (A : Matrix m p) (B : Matrix m q) i k → hcat A B i (k ↑ˡ q) P.≡ A i k
hcat-↑ˡ {p = p} {q} A B i k rewrite FP.splitAt-↑ˡ p k q = P.refl

hcat-↑ʳ : ∀ {m p q} (A : Matrix m p) (B : Matrix m q) i k → hcat A B i (p ↑ʳ k) P.≡ B i k
hcat-↑ʳ {p = p} {q} A B i k rewrite FP.splitAt-↑ʳ p q k = P.refl

-- Stacking commutes with right multiplication.
vcat-· : ∀ {p q k n} (A : Matrix p k) (B : Matrix q k) (C : Matrix k n) →
  (vcat A B · C) ≋ vcat (A · C) (B · C)
vcat-· {p} {q} A B C i j = fin-cases p q (λ i → (vcat A B · C) i j ≈ vcat (A · C) (B · C) i j)
  (λ m → trans (sum-cong-≋ (λ l → Semiring.reflexive R (P.cong (_* C l j) (vcat-↑ˡ A B m l))))
               (Semiring.reflexive R (P.sym (vcat-↑ˡ (A · C) (B · C) m j))))
  (λ m → trans (sum-cong-≋ (λ l → Semiring.reflexive R (P.cong (_* C l j) (vcat-↑ʳ A B m l))))
               (Semiring.reflexive R (P.sym (vcat-↑ʳ (A · C) (B · C) m j)))) i

-- Left multiplication distributes over placing side by side.
·-hcat : ∀ {m k p q} (D : Matrix m k) (A : Matrix k p) (B : Matrix k q) →
  (D · hcat A B) ≋ hcat (D · A) (D · B)
·-hcat {p = p} {q} D A B i l = fin-cases p q (λ l → (D · hcat A B) i l ≈ hcat (D · A) (D · B) i l)
  (λ m → trans (sum-cong-≋ (λ k → Semiring.reflexive R (P.cong (D i k *_) (hcat-↑ˡ A B k m))))
               (Semiring.reflexive R (P.sym (hcat-↑ˡ (D · A) (D · B) i m))))
  (λ m → trans (sum-cong-≋ (λ k → Semiring.reflexive R (P.cong (D i k *_) (hcat-↑ʳ A B k m))))
               (Semiring.reflexive R (P.sym (hcat-↑ʳ (D · A) (D · B) i m)))) l

-- A row of blocks times a column of blocks.
hcat-vcat : ∀ {m p q n} (A : Matrix m p) (B : Matrix m q) (C : Matrix p n) (D : Matrix q n) →
  (hcat A B · vcat C D) ≋ ((A · C) ⊞ (B · D))
hcat-vcat {p = p} {q} A B C D i j = trans (sum-split p q _)
  (+-cong (sum-cong-≋ {p} (λ k → Semiring.reflexive R (P.cong₂ _*_ (hcat-↑ˡ A B i k) (vcat-↑ˡ C D k j))))
          (sum-cong-≋ {q} (λ k → Semiring.reflexive R (P.cong₂ _*_ (hcat-↑ʳ A B i k) (vcat-↑ʳ C D k j)))))

-- Concatenation respects entrywise equality.
vcat-cong : ∀ {p q n} {A A′ : Matrix p n} {B B′ : Matrix q n} → A ≋ A′ → B ≋ B′ → vcat A B ≋ vcat A′ B′
vcat-cong {p} {q} {A = A} {A′} {B} {B′} e f i j = fin-cases p q (λ i → vcat A B i j ≈ vcat A′ B′ i j)
  (λ m → trans (Semiring.reflexive R (vcat-↑ˡ A B m j)) (trans (e m j) (Semiring.reflexive R (P.sym (vcat-↑ˡ A′ B′ m j)))))
  (λ m → trans (Semiring.reflexive R (vcat-↑ʳ A B m j)) (trans (f m j) (Semiring.reflexive R (P.sym (vcat-↑ʳ A′ B′ m j))))) i

hcat-cong : ∀ {m p q} {A A′ : Matrix m p} {B B′ : Matrix m q} → A ≋ A′ → B ≋ B′ → hcat A B ≋ hcat A′ B′
hcat-cong {p = p} {q} {A = A} {A′} {B} {B′} e f i l = fin-cases p q (λ l → hcat A B i l ≈ hcat A′ B′ i l)
  (λ m → trans (Semiring.reflexive R (hcat-↑ˡ A B i m)) (trans (e i m) (Semiring.reflexive R (P.sym (hcat-↑ˡ A′ B′ i m)))))
  (λ m → trans (Semiring.reflexive R (hcat-↑ʳ A B i m)) (trans (f i m) (Semiring.reflexive R (P.sym (hcat-↑ʳ A′ B′ i m))))) l

-- Left and right column blocks, and the eta law.
lcols : ∀ {m} p q → Matrix m (p ℕ.+ q) → Matrix m p
lcols p q M i k = M i (k ↑ˡ q)

rcols : ∀ {m} p q → Matrix m (p ℕ.+ q) → Matrix m q
rcols p q M i k = M i (p ↑ʳ k)

hcat-eta : ∀ {m} p q (M : Matrix m (p ℕ.+ q)) → M ≋ hcat (lcols p q M) (rcols p q M)
hcat-eta p q M i l = fin-cases p q (λ l → M i l ≈ hcat (lcols p q M) (rcols p q M) i l)
  (λ m → Semiring.reflexive R (P.sym (hcat-↑ˡ (lcols p q M) (rcols p q M) i m)))
  (λ m → Semiring.reflexive R (P.sym (hcat-↑ʳ (lcols p q M) (rcols p q M) i m))) l

-- Entrywise sum of blocks.
hcat-⊞ : ∀ {m p q} (A A′ : Matrix m p) (B B′ : Matrix m q) → (hcat A B ⊞ hcat A′ B′) ≋ hcat (A ⊞ A′) (B ⊞ B′)
hcat-⊞ {p = p} {q} A A′ B B′ i l = fin-cases p q (λ l → (hcat A B ⊞ hcat A′ B′) i l ≈ hcat (A ⊞ A′) (B ⊞ B′) i l)
  (λ m → trans (+-cong (Semiring.reflexive R (hcat-↑ˡ A B i m)) (Semiring.reflexive R (hcat-↑ˡ A′ B′ i m)))
               (Semiring.reflexive R (P.sym (hcat-↑ˡ (A ⊞ A′) (B ⊞ B′) i m))))
  (λ m → trans (+-cong (Semiring.reflexive R (hcat-↑ʳ A B i m)) (Semiring.reflexive R (hcat-↑ʳ A′ B′ i m)))
               (Semiring.reflexive R (P.sym (hcat-↑ʳ (A ⊞ A′) (B ⊞ B′) i m)))) l

-- Equal block rows have equal blocks.
hcat-left : ∀ {m p q} {A A′ : Matrix m p} {B B′ : Matrix m q} → hcat A B ≋ hcat A′ B′ → A ≋ A′
hcat-left {p = p} {q} {A = A} {A′} {B} {B′} e i k =
  trans (sym (Semiring.reflexive R (hcat-↑ˡ A B i k))) (trans (e i (k ↑ˡ q)) (Semiring.reflexive R (hcat-↑ˡ A′ B′ i k)))

hcat-right : ∀ {m p q} {A A′ : Matrix m p} {B B′ : Matrix m q} → hcat A B ≋ hcat A′ B′ → B ≋ B′
hcat-right {p = p} {q} {A = A} {A′} {B} {B′} e i k =
  trans (sym (Semiring.reflexive R (hcat-↑ʳ A B i k))) (trans (e i (p ↑ʳ k)) (Semiring.reflexive R (hcat-↑ʳ A′ B′ i k)))
