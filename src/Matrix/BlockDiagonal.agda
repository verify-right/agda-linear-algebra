{-# OPTIONS --safe --without-K #-}
-- Block-diagonal matrices with square blocks: the case m = n, p = q of `Matrix.BlockSum`.
--
-- `bd P Q` = [[P, 0], [0, Q]] (`vcat (hcat P 0) (hcat 0 Q)`) satisfies
--   bd P Q · vcat X Y ≋ vcat (P·X) (Q·Y),   bd P′ Q′ · bd P Q ≋ bd (P′·P) (Q′·Q),   bd I I ≋ I,
-- so bd P Q is invertible when P and Q are (`bd-invertible`). Acting by bd I U on [G ; A] changes
-- only the A part: this is how a presentation A is replaced by an equivalent one beneath extra rows G.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.BlockDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-trans; I)
open import Matrix.BlockCat semiring using (vcat)
open import Matrix.BlockSum semiring using (_⊕_; ⊕-cong; ⊕-I; ⊕-·; ⊕-vcat)
open import Matrix.Equivalence R using (Invertible)
open import Data.Nat.Base as ℕ using (ℕ)

bd : ∀ {k m} → Matrix k k → Matrix m m → Matrix (k ℕ.+ m) (k ℕ.+ m)
bd = _⊕_

bd-vcat : ∀ {k m n} (P : Matrix k k) (Q : Matrix m m) (X : Matrix k n) (Y : Matrix m n) →
  (bd P Q · vcat X Y) ≋ vcat (P · X) (Q · Y)
bd-vcat = ⊕-vcat

bd-cong : ∀ {k m} {P P′ : Matrix k k} {Q Q′ : Matrix m m} → P ≋ P′ → Q ≋ Q′ → bd P Q ≋ bd P′ Q′
bd-cong = ⊕-cong

bd-bd : ∀ {k m} (P′ P : Matrix k k) (Q′ Q : Matrix m m) → (bd P′ Q′ · bd P Q) ≋ bd (P′ · P) (Q′ · Q)
bd-bd P′ P Q′ Q = ⊕-· P′ Q′ P Q

bd-I : ∀ {k m} → bd (I {k}) (I {m}) ≋ I
bd-I {k} {m} = ⊕-I {k} {m}

bd-invertible : ∀ {k m} {P : Matrix k k} {Q : Matrix m m} → Invertible P → Invertible Q → Invertible (bd P Q)
bd-invertible {k} {m} {P = P} {Q} p q = record
  { inverse = bd P⁻ Q⁻
  ; left = ≋-trans (bd-bd P⁻ P Q⁻ Q) (≋-trans (bd-cong (Invertible.left p) (Invertible.left q)) (bd-I {k} {m}))
  ; right = ≋-trans (bd-bd P P⁻ Q Q⁻) (≋-trans (bd-cong (Invertible.right p) (Invertible.right q)) (bd-I {k} {m}))
  }
  where
  P⁻ = Invertible.inverse p
  Q⁻ = Invertible.inverse q
