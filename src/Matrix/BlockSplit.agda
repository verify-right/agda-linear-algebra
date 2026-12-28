{-# OPTIONS --safe --without-K #-}
-- Block split and join: Mat (n + n) ≅ M₂ (Mat n), multiplicative over any semiring.
--
-- An (n+n)×(n+n) matrix is a 2×2 array of n×n blocks. `split` cuts along the index decomposition
-- Fin (n + n) = Fin n ⊎ Fin n, and `join` reassembles with `vcat`/`hcat` of `Matrix.BlockCat`. Then
--   join (split A) ≋ A,   split _ (join X) ≃ X,
--   split n (A · B) ≃ split n A ⊡ split n B   (block product ⊡),   split n I ≃ Iᵇ,   split n (A ⊞ B) ≃ split n A ⊞ᵇ split n B.
-- Equalities are pointwise (`_≋_`, `_≃_`); no commutativity and no extensionality is used.
-- This is the block decomposition on which recursive (Strassen-type) matrix multiplication is built.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (Semiring)
module Matrix.BlockSplit {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (_≈_; _+_; 0#; 1#; refl; sym; trans; +-cong; reflexive)
open import Matrix.Base R using (Matrix; _·_; _≋_; I; ≋-refl; ≋-sym; ≋-trans; ·-cong)
open import Matrix.BlockCat R using (vcat; hcat; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; fin-cases; vcat-cong; hcat-cong)
open import Matrix.IdentityBlocks R using (I-ll; I-rr; I-lr; I-rl)
open import Algebra.FinSumBlocks (Semiring.+-monoid R) using () renaming (sum-+ to sum-split)
open import Matrix.Addition R using (_⊞_; ⊞-cong)
open import Data.Nat.Base as ℕ using (ℕ)
import Level
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
import Relation.Binary.PropositionalEquality as P

-- 2×2 arrays of n×n blocks.
record Blocks (n : ℕ) : Set c where
  constructor blocks
  field tl tr bl br : Matrix n n
open Blocks

record _≃_ {n} (X Y : Blocks n) : Set (c Level.⊔ ℓ) where
  constructor eqb
  field
    tl≋ : tl X ≋ tl Y
    tr≋ : tr X ≋ tr Y
    bl≋ : bl X ≋ bl Y
    br≋ : br X ≋ br Y
  
open _≃_

-- Block product, sum, zero and identity.
_⊡_ : ∀ {n} → Blocks n → Blocks n → Blocks n
X ⊡ Y = blocks ((tl X · tl Y) ⊞ (tr X · bl Y)) ((tl X · tr Y) ⊞ (tr X · br Y))
                ((bl X · tl Y) ⊞ (br X · bl Y)) ((bl X · tr Y) ⊞ (br X · br Y))

_⊞ᵇ_ : ∀ {n} → Blocks n → Blocks n → Blocks n
X ⊞ᵇ Y = blocks (tl X ⊞ tl Y) (tr X ⊞ tr Y) (bl X ⊞ bl Y) (br X ⊞ br Y)

Zᵇ : ∀ {n} → Blocks n
Zᵇ = blocks (λ _ _ → 0#) (λ _ _ → 0#) (λ _ _ → 0#) (λ _ _ → 0#)

Iᵇ : ∀ {n} → Blocks n
Iᵇ = blocks I (λ _ _ → 0#) (λ _ _ → 0#) I

⊡-cong : ∀ {n} {X X′ Y Y′ : Blocks n} → X ≃ X′ → Y ≃ Y′ → (X ⊡ Y) ≃ (X′ ⊡ Y′)
⊡-cong e f = eqb (⊞-cong (·-cong (tl≋ e) (tl≋ f)) (·-cong (tr≋ e) (bl≋ f)))
                 (⊞-cong (·-cong (tl≋ e) (tr≋ f)) (·-cong (tr≋ e) (br≋ f)))
                 (⊞-cong (·-cong (bl≋ e) (tl≋ f)) (·-cong (br≋ e) (bl≋ f)))
                 (⊞-cong (·-cong (bl≋ e) (tr≋ f)) (·-cong (br≋ e) (br≋ f)))

≃-sym : ∀ {n} {X Y : Blocks n} → X ≃ Y → Y ≃ X
≃-sym e = eqb (≋-sym (tl≋ e)) (≋-sym (tr≋ e)) (≋-sym (bl≋ e)) (≋-sym (br≋ e))

≃-trans : ∀ {n} {X Y Z : Blocks n} → X ≃ Y → Y ≃ Z → X ≃ Z
≃-trans e f = eqb (≋-trans (tl≋ e) (tl≋ f)) (≋-trans (tr≋ e) (tr≋ f)) (≋-trans (bl≋ e) (bl≋ f)) (≋-trans (br≋ e) (br≋ f))

split : ∀ n → Matrix (n ℕ.+ n) (n ℕ.+ n) → Blocks n
split n A = blocks (λ i j → A (i ↑ˡ n) (j ↑ˡ n)) (λ i j → A (i ↑ˡ n) (n ↑ʳ j))
                     (λ i j → A (n ↑ʳ i) (j ↑ˡ n)) (λ i j → A (n ↑ʳ i) (n ↑ʳ j))

join : ∀ {n} → Blocks n → Matrix (n ℕ.+ n) (n ℕ.+ n)
join X = vcat (hcat (tl X) (tr X)) (hcat (bl X) (br X))

split-cong : ∀ {n} {A B : Matrix (n ℕ.+ n) (n ℕ.+ n)} → A ≋ B → split n A ≃ split n B
split-cong {n} e = eqb (λ i j → e (i ↑ˡ n) (j ↑ˡ n)) (λ i j → e (i ↑ˡ n) (n ↑ʳ j))
                       (λ i j → e (n ↑ʳ i) (j ↑ˡ n)) (λ i j → e (n ↑ʳ i) (n ↑ʳ j))

join-cong : ∀ {n} {X Y : Blocks n} → X ≃ Y → join X ≋ join Y
join-cong e = vcat-cong (hcat-cong (tl≋ e) (tr≋ e)) (hcat-cong (bl≋ e) (br≋ e))

-- Entries of `join` on block indices.
join-ll : ∀ {n} (X : Blocks n) i j → join X (i ↑ˡ n) (j ↑ˡ n) P.≡ tl X i j
join-ll {n} X i j = P.trans (vcat-↑ˡ (hcat (tl X) (tr X)) (hcat (bl X) (br X)) i (j ↑ˡ n)) (hcat-↑ˡ (tl X) (tr X) i j)
join-lr : ∀ {n} (X : Blocks n) i j → join X (i ↑ˡ n) (n ↑ʳ j) P.≡ tr X i j
join-lr {n} X i j = P.trans (vcat-↑ˡ (hcat (tl X) (tr X)) (hcat (bl X) (br X)) i (n ↑ʳ j)) (hcat-↑ʳ (tl X) (tr X) i j)
join-rl : ∀ {n} (X : Blocks n) i j → join X (n ↑ʳ i) (j ↑ˡ n) P.≡ bl X i j
join-rl {n} X i j = P.trans (vcat-↑ʳ (hcat (tl X) (tr X)) (hcat (bl X) (br X)) i (j ↑ˡ n)) (hcat-↑ˡ (bl X) (br X) i j)
join-rr : ∀ {n} (X : Blocks n) i j → join X (n ↑ʳ i) (n ↑ʳ j) P.≡ br X i j
join-rr {n} X i j = P.trans (vcat-↑ʳ (hcat (tl X) (tr X)) (hcat (bl X) (br X)) i (n ↑ʳ j)) (hcat-↑ʳ (bl X) (br X) i j)

-- The two maps are inverse.
split-join : ∀ {n} (X : Blocks n) → split _ (join X) ≃ X
split-join X = eqb (λ i j → reflexive (join-ll X i j)) (λ i j → reflexive (join-lr X i j))
                   (λ i j → reflexive (join-rl X i j)) (λ i j → reflexive (join-rr X i j))

join-split : ∀ n (A : Matrix (n ℕ.+ n) (n ℕ.+ n)) → join (split n A) ≋ A
join-split n A i j = fin-cases n n (λ (i : Fin (n ℕ.+ n)) → join (split n A) i j ≈ A i j)
  (λ a → fin-cases n n (λ (j : Fin (n ℕ.+ n)) → join (split n A) (a ↑ˡ n) j ≈ A (a ↑ˡ n) j)
           (λ b → reflexive (join-ll (split n A) a b)) (λ b → reflexive (join-lr (split n A) a b)) j)
  (λ a → fin-cases n n (λ (j : Fin (n ℕ.+ n)) → join (split n A) (n ↑ʳ a) j ≈ A (n ↑ʳ a) j)
           (λ b → reflexive (join-rl (split n A) a b)) (λ b → reflexive (join-rr (split n A) a b)) j) i

-- split is a semiring homomorphism onto block matrices.
split-· : ∀ n (A B : Matrix (n ℕ.+ n) (n ℕ.+ n)) → split n (A · B) ≃ (split n A ⊡ split n B)
split-· n A B = eqb (λ i j → sum-split n n _) (λ i j → sum-split n n _) (λ i j → sum-split n n _) (λ i j → sum-split n n _)

split-⊞ : ∀ n (A B : Matrix (n ℕ.+ n) (n ℕ.+ n)) → split n (A ⊞ B) ≃ (split n A ⊞ᵇ split n B)
split-⊞ n A B = eqb (λ i j → refl) (λ i j → refl) (λ i j → refl) (λ i j → refl)

split-0 : ∀ n → split n (λ _ _ → 0#) ≃ Zᵇ
split-0 n = eqb (λ i j → refl) (λ i j → refl) (λ i j → refl) (λ i j → refl)

split-I : ∀ n → split n I ≃ Iᵇ
split-I n = eqb (λ i j → I-ll n i j) (λ i j → I-lr n i j) (λ i j → I-rl n j i) (λ i j → I-rr n i j)

-- join is multiplicative as well, being inverse to a multiplicative bijection.
join-⊡ : ∀ {n} (X Y : Blocks n) → join (X ⊡ Y) ≋ (join X · join Y)
join-⊡ {n} X Y = ≋-trans (join-cong (≃-sym step)) (join-split n (join X · join Y))
  where
  step : split n (join X · join Y) ≃ (X ⊡ Y)
  step = ≃-trans (split-· n (join X) (join Y)) (⊡-cong (split-join X) (split-join Y))
