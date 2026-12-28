{-# OPTIONS --safe --without-K #-}
-- Sparse kernel data for corner matrices, over a finite field.
--
-- `Sparse H z` packages the hypotheses of `Arithmetic.SparseNullity.sparse-nullity`: an injective enumeration of z
-- vanishing columns of H, and for every other column a row that meets x only in that column. The nullity of H is z
-- (`sparse-nullity′`). For the block matrix [[a, 0], [0, H]] the data of H extends: the new column is enumerated
-- exactly when a = 0 (`corner-sparse`). Induction on a Smith diagonal then gives its nullity
-- (`Arithmetic.SmithModPNullity`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.SparseCorner {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (suc; zero)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import Arithmetic.SparseNullity isField inverse nontrivial using (sparse-nullity)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#; zeroˡ; +-identityˡ; +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

-- The disjunction of `locate`.
Locate : ∀ {m n z} → Matrix m n → (Fin z → Fin n) → Fin n → Set
Locate {m} {z = z} H pos j = (Σ (Fin z) λ k → pos k ≡ j) ⊎
  (Σ (Fin m) λ i → H i j ≢ 0# × (∀ x → dot (H i) x ≡ H i j ⊗ x j))

record Sparse {m n} (H : Matrix m n) (z : ℕ) : Set where
  field
    pos : Fin z → Fin n
    pos-inj : ∀ {k l} → pos k ≡ pos l → k ≡ l
    vanishes : ∀ i k → H i (pos k) ≡ 0#
    locate : ∀ j → Locate H pos j
open Sparse public

sparse-nullity′ : ∀ {m n z} {H : Matrix m n} → Sparse H z → Solve.nullity H ≡ z
sparse-nullity′ {H = H} S = sparse-nullity H (pos S) (pos-inj S) (vanishes S) (locate S)

private
  zero-row : ∀ {n} (r : Row n) → (∀ j → r j ≡ 0#) → ∀ x → dot r x ≡ 0#
  zero-row {n} r e x = trans (sum-cong-≋ {n} (λ i → trans (cong (_⊗ x i) (e i)) (zeroˡ (x i)))) (sum-zero n)

  dot-rest : ∀ {m n} (H : Matrix m n) (r : Row (suc n)) (i : Fin m) → r fzero ≡ 0# → (∀ j → r (fsuc j) ≡ H i j) →
    ∀ x → dot r x ≡ dot (H i) (λ j → x (fsuc j))
  dot-rest {n = n} H r i c0 same x = trans (cong₂ _⊕_ (trans (cong (_⊗ x fzero) c0) (zeroˡ (x fzero)))
    (sum-cong-≋ {n} (λ j → cong (_⊗ x (fsuc j)) (same j)))) (+-identityˡ _)

module _ {m n z} (H : Matrix m n) (H′ : Matrix (suc m) (suc n)) (a : Fin q)
  (e00 : H′ fzero fzero ≡ a) (e0s : ∀ j → H′ fzero (fsuc j) ≡ 0#) (es0 : ∀ i → H′ (fsuc i) fzero ≡ 0#)
  (ess : ∀ i j → H′ (fsuc i) (fsuc j) ≡ H i j) (S : Sparse H z) where

  private
    first-row : ∀ x → dot (H′ fzero) x ≡ H′ fzero fzero ⊗ x fzero
    first-row x = trans (cong ((H′ fzero fzero ⊗ x fzero) ⊕_) (zero-row (λ j → H′ fzero (fsuc j)) e0s (λ j → x (fsuc j))))
      (+-identityʳ _)

    -- Columns other than the first: rows of H lift to rows of H′.
    rest : ∀ j′ → (Σ (Fin z) λ k → pos S k ≡ j′) ⊎
      (Σ (Fin m) λ i → H i j′ ≢ 0# × (∀ x → dot (H i) x ≡ H i j′ ⊗ x j′)) →
      (Σ (Fin z) λ k → pos S k ≡ j′) ⊎
      (Σ (Fin (suc m)) λ i → H′ i (fsuc j′) ≢ 0# × (∀ x → dot (H′ i) x ≡ H′ i (fsuc j′) ⊗ x (fsuc j′)))
    rest j′ (inj₁ w) = inj₁ w
    rest j′ (inj₂ (i , nz , rd)) = inj₂ (fsuc i ,
      (λ h → nz (trans (sym (ess i j′)) h)) ,
      λ x → trans (dot-rest H (H′ (fsuc i)) i (es0 i) (ess i) x)
        (trans (rd (λ j → x (fsuc j))) (cong (_⊗ x (fsuc j′)) (sym (ess i j′)))))

  corner-sparse₁ : a ≢ 0# → Sparse H′ z
  corner-sparse₁ nz = record
    { pos = λ k → fsuc (pos S k)
    ; pos-inj = λ e → pos-inj S (suc-injective e)
    ; vanishes = λ { fzero k → e0s (pos S k) ; (fsuc i) k → trans (ess i (pos S k)) (vanishes S i k) }
    ; locate = λ { fzero → inj₂ (fzero , (λ h → nz (trans (sym e00) h)) , first-row)
                 ; (fsuc j′) → shift (rest j′ (locate S j′)) }
    }
    where
    shift : ∀ {j′} → (Σ (Fin z) λ k → pos S k ≡ j′) ⊎ _ → _
    shift (inj₁ (k , e)) = inj₁ (k , cong fsuc e)
    shift (inj₂ w) = inj₂ w

  corner-sparse₀ : a ≡ 0# → Sparse H′ (suc z)
  corner-sparse₀ a0 = record
    { pos = λ { fzero → fzero ; (fsuc k) → fsuc (pos S k) }
    ; pos-inj = λ { {fzero} {fzero} _ → refl ; {fsuc k} {fsuc l} e → cong fsuc (pos-inj S (suc-injective e)) }
    ; vanishes = λ { fzero fzero → trans e00 a0 ; (fsuc i) fzero → es0 i
                   ; fzero (fsuc k) → e0s (pos S k) ; (fsuc i) (fsuc k) → trans (ess i (pos S k)) (vanishes S i k) }
    ; locate = λ { fzero → inj₁ (fzero , refl) ; (fsuc j′) → shift (rest j′ (locate S j′)) }
    }
    where
    shift : ∀ {j′} → (Σ (Fin z) λ k → pos S k ≡ j′) ⊎ _ → _
    shift (inj₁ (k , e)) = inj₁ (fsuc k , cong fsuc e)
    shift (inj₂ w) = inj₂ w
