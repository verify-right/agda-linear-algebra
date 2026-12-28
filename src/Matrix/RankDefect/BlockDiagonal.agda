{-# OPTIONS --safe --without-K #-}
-- Rank defects of block-diagonal matrices add.
--
--   bdiag P Q = [[P, 0], [0, Q]]            (P : m × n, Q : p × q; any shapes)
--   defect-bdiag  Defect r A A′ → Defect s B B′ → Defect (r + s) (bdiag A B) (bdiag A′ B′)
--
-- Proof.  bdiag P Q · bdiag P′ Q′ ≋ bdiag (P·P′) (Q·Q′), and bdiag is additive
-- on entrywise differences.  Hence from A − A′ = X·Y and B − B′ = X′·Y′,
--   bdiag A B − bdiag A′ B′ = bdiag (X·Y) (X′·Y′) = bdiag X X′ · bdiag Y Y′,
-- a factorisation through r + s columns.
-- bdiag is the direct sum of `Matrix.BlockSum`.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (CommutativeRing)

module Matrix.RankDefect.BlockDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (_-_; semiring; -‿inverseʳ; 0#)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-sym; ≋-trans)
open import Matrix.BlockCat semiring using (vcat)
open import Matrix.BlockSum semiring using (_⊕_; ⊕-cong; ⊕-·; ⊕-vcat; ⊕-zip)
open import Matrix.RankDefect.Core R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_,_)

bdiag : ∀ {m n p q} → Matrix m n → Matrix p q → Matrix (m ℕ.+ p) (n ℕ.+ q)
bdiag = _⊕_

bdiag-vcat : ∀ {m n p q k} (P : Matrix m n) (Q : Matrix p q) (X : Matrix n k) (Y : Matrix q k) →
  (bdiag P Q · vcat X Y) ≋ vcat (P · X) (Q · Y)
bdiag-vcat = ⊕-vcat

-- Block-diagonal matrices multiply blockwise.
bdiag-· : ∀ {m n p q a b} (P′ : Matrix m n) (P : Matrix n a) (Q′ : Matrix p q) (Q : Matrix q b) →
  (bdiag P′ Q′ · bdiag P Q) ≋ bdiag (P′ · P) (Q′ · Q)
bdiag-· P′ P Q′ Q = ⊕-· P′ Q′ P Q

-- Additivity of bdiag on entrywise differences.
bdiag-⊟ : ∀ {m n p q} (A A′ : Matrix m n) (B B′ : Matrix p q) →
  (bdiag (A ⊟ A′) (B ⊟ B′)) ≋ (bdiag A B ⊟ bdiag A′ B′)
bdiag-⊟ A A′ B B′ = ≋-sym (⊕-zip _-_ (-‿inverseʳ 0#) A A′ B B′)

defect-bdiag : ∀ {m n p q r s} {A A′ : Matrix m n} {B B′ : Matrix p q}
             → Defect r A A′ → Defect s B B′ → Defect (r ℕ.+ s) (bdiag A B) (bdiag A′ B′)
defect-bdiag {A = A} {A′} {B} {B′} (X , Y , e) (X′ , Y′ , e′) =
  bdiag X X′ , bdiag Y Y′ ,
  ≋-trans (≋-sym (bdiag-⊟ A A′ B B′))
    (≋-trans (⊕-cong e e′) (≋-sym (bdiag-· X Y X′ Y′)))
