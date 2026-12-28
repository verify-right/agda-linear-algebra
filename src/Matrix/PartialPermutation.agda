{-# OPTIONS --safe --without-K #-}
-- Partial permutation matrices and their determinantal rank.
--
-- `PP M r` says that M : m × n has exactly r nonzero entries, all equal to 1, no two in the same row or column:
-- there are injections ι : Fin r → Fin m and κ : Fin r → Fin n with M (ι a) (κ a) = 1 and M x y = 0 off these r positions.
--   * `pp-leading`: the minor on rows ι and columns κ is det I = 1;
--   * `pp-vanishing`: every (r+1)-minor vanishes: its rows are either repeated or contain a zero row, by pigeonhole;
--   * `pp-rank`: if 1 ≉ 0, some r-minor is nonzero and every (r+1)-minor vanishes (determinantal rank r).
-- No field structure is used. Direct sums of partial permutation matrices are handled in `Matrix.PartialPermutationSum`.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §3 (minors) and Ch. VI §3 (rank).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.PartialPermutation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Base using (tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘; lookup∘tabulate)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.Determinant R using (det; det-cong; det-row-scale; det-identity; ∏; D; Row)
open import Matrix.Adjugate R using (repeated-rows)
open import Matrix.IdentityBlocks semiring using (I-same; I-off)

record PP {m n} (M : Matrix m n) (r : ℕ) : Set (c ⊔ ℓ) where
  field
    ι : Fin r → Fin m
    κ : Fin r → Fin n
    ι-inj : ∀ {a b} → ι a P.≡ ι b → a P.≡ b
    κ-inj : ∀ {a b} → κ a P.≡ κ b → a P.≡ b
    hit : ∀ a → M (ι a) (κ a) ≈ 1#
    miss : ∀ x y → (∀ a → ι a P.≡ x → κ a P.≡ y → ⊥) → M x y ≈ 0#

-- The zero matrix is the partial permutation matrix with no ones.
pp-zero : ∀ {m n} (M : Matrix m n) → (∀ x y → M x y ≈ 0#) → PP M 0
pp-zero M z = record { ι = λ () ; κ = λ () ; ι-inj = λ {a} → λ { {} } ; κ-inj = λ { {} } ; hit = λ () ; miss = λ x y _ → z x y }

pp-cong : ∀ {m n r} {M N : Matrix m n} → (∀ x y → M x y ≈ N x y) → PP M r → PP N r
pp-cong e p = record
  { ι = ι ; κ = κ ; ι-inj = ι-inj ; κ-inj = κ-inj
  ; hit = λ a → trans (sym (e _ _)) (hit a) ; miss = λ x y h → trans (sym (e x y)) (miss x y h) }
  where open PP p

private
  ∏-zero : ∀ {n} (x : Fin n → Carrier) (u : Fin n) → x u ≈ 0# → ∏ x ≈ 0#
  ∏-zero x Fin.zero e = trans (*-congʳ e) (zeroˡ _)
  ∏-zero x (Fin.suc u) e = trans (*-congˡ (∏-zero (λ i → x (Fin.suc i)) u e)) (zeroʳ _)

-- A matrix with a zero row has determinant 0.
zero-row : ∀ {n} (N : Matrix n n) (u : Fin n) → (∀ v → N u v ≈ 0#) → det N ≈ 0#
zero-row {n} N u z = trans (det-cong {M = N} {N = λ i j → x i * N i j} entry)
  (trans (det-row-scale x N) (trans (*-congʳ {det N} (∏-zero x u x-u)) (zeroˡ _)))
  where
  x : Fin n → Carrier
  x i with i FP.≟ u
  ... | yes _ = 0#
  ... | no _ = 1#
  x-u : x u ≈ 0#
  x-u with u FP.≟ u
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne P.refl)
  entry : ∀ i j → N i j ≈ x i * N i j
  entry i j with i FP.≟ u
  ... | yes P.refl = trans (z j) (sym (zeroˡ _))
  ... | no _ = sym (*-identityˡ _)

-- A minor with two equal rows vanishes.
repeated-minor : ∀ {m n k} (M : Matrix m n) (f : Fin k → Fin m) (j : Fin k → Fin n) (u v : Fin k) →
  u Fin.< v → f u P.≡ f v → det (λ a b → M (f a) (j b)) ≈ 0#
repeated-minor {m} {n} {k} M f j u v lt eq = trans (reflexive (P.cong D (tabulate-∘ rowsA f)))
  (repeated-rows rowsA (tabulate f) lt (P.trans (lookup∘tabulate f u) (P.trans eq (P.sym (lookup∘tabulate f v)))))
  where
  rowsA : Fin m → Row k
  rowsA r s = M r (j s)

module _ {m n r} {M : Matrix m n} (p : PP M r) where
  open PP p

  off-diagonal : ∀ {a b} → ¬ (a P.≡ b) → M (ι a) (κ b) ≈ 0#
  off-diagonal {a} {b} ne = miss _ _ λ c ic kc → ne (P.trans (P.sym (ι-inj ic)) (κ-inj kc))

  -- The minor on the r ones is det I = 1.
  pp-leading : det (λ a b → M (ι a) (κ b)) ≈ 1#
  pp-leading = trans (det-cong {M = λ a b → M (ι a) (κ b)} {N = I} entry) (det-identity r)
    where
    entry : ∀ a b → M (ι a) (κ b) ≈ I a b
    entry a b with a FP.≟ b
    ... | yes P.refl = trans (hit a) (sym (I-same a))
    ... | no ne = trans (off-diagonal ne) (sym (I-off a b ne))

  -- Every (r+1)-minor vanishes.
  pp-vanishing : (i : Fin (suc r) → Fin m) (j : Fin (suc r) → Fin n) → det (λ a b → M (i a) (j b)) ≈ 0#
  pp-vanishing i j with FP.all? (λ a → FP.any? (λ c → ι c FP.≟ i a))
  ... | yes h = repeated-minor M i j u v lt (P.trans (P.sym (proj₂ (h u))) (P.trans (P.cong ι eq) (proj₂ (h v))))
    where
    g : Fin (suc r) → Fin r
    g a = proj₁ (h a)
    pg = FP.pigeonhole (NP.n<1+n r) g
    u = proj₁ pg
    v = proj₁ (proj₂ pg)
    lt = proj₁ (proj₂ (proj₂ pg))
    eq = proj₂ (proj₂ (proj₂ pg))
  ... | no ¬h with FP.¬∀⇒∃¬ (suc r) _ (λ a → FP.any? (λ c → ι c FP.≟ i a)) ¬h
  ...   | a , ¬ex = zero-row (λ x y → M (i x) (j y)) a (λ v → miss (i a) (j v) (λ c ic _ → ¬ex (c , ic)))

-- Determinantal rank: some r-minor is nonzero (if 1 ≉ 0) and every (r+1)-minor vanishes.
pp-nonzero : ¬ (1# ≈ 0#) → ∀ {m n r} {M : Matrix m n} (p : PP M r) →
  ¬ (det (λ a b → M (PP.ι p a) (PP.κ p b)) ≈ 0#)
pp-nonzero 1≉0 p e = 1≉0 (trans (sym (pp-leading p)) e)
