{-# OPTIONS --safe --without-K #-}
-- The determinant of a block-diagonal matrix is the product of the blocks' determinants.
--
--     det (bd P Q) = det P · det Q                                                   (`det-bd`)
-- for P : k × k, Q : m × m and `bd` from `Matrix.BlockDiagonal`. This is the case C = 0 of
-- `Matrix.Determinant.BlockTriangular.det-ut`. Its cases P = I and Q = I are `det-bd-left` and `det-bd-right`;
-- commutativity of R gives det (bd P Q) = det (bd Q P) (`det-bd-swap`).
-- `bd-ll`, `bd-lr`, `bd-rl`, `bd-rr` are the entries of bd P Q by block.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.8.5 (determinants of block matrices).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.DeterminantBlockDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.BlockCat semiring using (hcat; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ)
open import Matrix.BlockDiagonal R using (bd)
open import Matrix.Determinant R using (det; det-identity)
open import Matrix.Determinant.BlockTriangular R using (det-ut)

-- The zero block.
Z : ∀ {a b} → Matrix a b
Z _ _ = 0#

-- Entries of bd, by block.
bd-ll : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) a b → bd P Q (a ↑ˡ m) (b ↑ˡ m) P.≡ P a b
bd-ll {k} {m} P Q a b = P.trans (vcat-↑ˡ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) a (b ↑ˡ m)) (hcat-↑ˡ P (Z {k} {m}) a b)

bd-lr : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) a y → bd P Q (a ↑ˡ m) (k ↑ʳ y) P.≡ 0#
bd-lr {k} {m} P Q a y = P.trans (vcat-↑ˡ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) a (k ↑ʳ y)) (hcat-↑ʳ P (Z {k} {m}) a y)

bd-rl : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) x b → bd P Q (k ↑ʳ x) (b ↑ˡ m) P.≡ 0#
bd-rl {k} {m} P Q x b = P.trans (vcat-↑ʳ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) x (b ↑ˡ m)) (hcat-↑ˡ (Z {m} {k}) Q x b)

bd-rr : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) x y → bd P Q (k ↑ʳ x) (k ↑ʳ y) P.≡ Q x y
bd-rr {k} {m} P Q x y = P.trans (vcat-↑ʳ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) x (k ↑ʳ y)) (hcat-↑ʳ (Z {m} {k}) Q x y)

------------------------------------------------------------------------
-- Determinants

det-bd : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) → det (bd P Q) ≈ det P * det Q
det-bd P Q = det-ut P Z Q

det-bd-swap : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) → det (bd P Q) ≈ det (bd Q P)
det-bd-swap P Q = trans (det-bd P Q) (trans (*-comm _ _) (sym (det-bd Q P)))

det-bd-left : ∀ k {m} (Q : Matrix m m) → det (bd (I {k}) Q) ≈ det Q
det-bd-left k Q = trans (det-bd (I {k}) Q) (trans (*-congʳ (det-identity k)) (*-identityˡ _))

det-bd-right : ∀ {k} (P : Matrix k k) m → det (bd P (I {m})) ≈ det P
det-bd-right P m = trans (det-bd P (I {m})) (trans (*-congˡ (det-identity m)) (*-identityʳ _))
