{-# OPTIONS --safe --without-K #-}
-- The determinant of a block-upper-triangular matrix over a commutative ring.
--
--     det [P C; 0 S] = det P · det S                                              (`det-ut`)
--
-- for P : k × k, C : k × n, S : n × n. The proof takes out one block at a time with the universal property of
-- the determinant (`Matrix.Determinant.Multilinear`):
--   * the last rows are [0 S] = S · [0 I], so det [P C; 0 S] = det S · det [P C; 0 I]        (`det-bottom`);
--   * the first rows of the transpose are [Pᵀ 0] = Pᵀ · [I 0], so
--     det [P C; 0 I] = det P · det [I 0; Cᵀ I]                                               (`det-top`);
--   * [I 0; Cᵀ I] is lower triangular with unit diagonal, so its determinant is 1.
-- `Matrix.Determinant.Block.det-block` is the case k = 1 and `Matrix.DeterminantBlockDiagonal.det-bd` the case C = 0.
-- References: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4; R. Horn and C. Johnson, Matrix Analysis,
--   2nd ed., §0.8.5; Mathlib `Matrix.det_fromBlocks_zero₂₁` (the same statement, proved there by permutation sums).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.BlockTriangular {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; _<_; splitAt; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ·-identityʳ; sum-cong-≋; sum-zero)
open import Matrix.Identity semiring using (I-sym)
open import Matrix.BlockCat semiring using (vcat; hcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; ·-hcat; vcat-cong; hcat-cong)
open import Matrix.Concat using (interchange; vcat-transpose)
open import Matrix.IdentityBlocks semiring using (I-off; I-same)
open import Matrix.Determinant R using (det; det-cong)
open import Matrix.Determinant.Multilinear R using (det-top; det-bottom)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.Determinant.Triangular R using (unitriangular)

private
  Z : ∀ {m n} → Matrix m n
  Z _ _ = 0#

  times-zero : ∀ {m k n} (X : Matrix m k) → (X · Z {k} {n}) ≋ Z
  times-zero {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

-- [P C; 0 S]
ut : ∀ {k n} → Matrix k k → Matrix k n → Matrix n n → Matrix (k ℕ.+ n) (k ℕ.+ n)
ut {k} {n} P C S = vcat (hcat P C) (hcat (Z {n} {k}) S)

private
  I-swap : ∀ {k} (i j : Fin k) → I i j ≈ I j i
  I-swap i j = reflexive (I-sym i j)

  -- [A B; C D]ᵀ = [Aᵀ Cᵀ; Bᵀ Dᵀ]
  block-transpose : ∀ {k n} (A : Matrix k k) (B : Matrix k n) (C : Matrix n k) (D : Matrix n n) i j →
    vcat (hcat A B) (hcat C D) j i P.≡ vcat (hcat (λ i j → A j i) (λ i j → C j i)) (hcat (λ i j → B j i) (λ i j → D j i)) i j
  block-transpose {k} A B C D i j = P.trans columns (interchange (λ i j → A j i) (λ i j → B j i) (λ i j → C j i) (λ i j → D j i) i j)
    where
    columns : vcat (hcat A B) (hcat C D) j i P.≡
              hcat (vcat (λ i j → A j i) (λ i j → B j i)) (vcat (λ i j → C j i) (λ i j → D j i)) i j
    columns with splitAt k j
    ... | inj₁ a = P.sym (vcat-transpose (λ i j → A j i) (λ i j → B j i) i a)
    ... | inj₂ b = P.sym (vcat-transpose (λ i j → C j i) (λ i j → D j i) i b)

  -- det [I C; 0 I] = 1.
  det-unit : ∀ {k n} (C : Matrix k n) → det (ut (I {k}) C (I {n})) ≈ 1#
  det-unit {k} {n} C = unitriangular U
    (fin-cases k n _
      (λ a → fin-cases k n _
        (λ b lt → trans (ll a b) (I-off a b (λ e → FP.<⇒≢ lt (P.cong (_↑ˡ n) (P.sym e)))))
        (λ y lt → ⊥-elim (NP.<-asym lt (above a y))))
      (λ x → fin-cases k n _
        (λ b _ → reflexive (P.trans (vcat-↑ʳ (hcat I C) (hcat Z I) x (b ↑ˡ n)) (hcat-↑ˡ (Z {n} {k}) I x b)))
        (λ y lt → trans (rr x y) (I-off x y (λ e → FP.<⇒≢ lt (P.cong (k ↑ʳ_) (P.sym e)))))))
    (fin-cases k n _ (λ a → trans (ll a a) (I-same a)) (λ x → trans (rr x x) (I-same x)))
    where
    U = ut (I {k}) C (I {n})
    ll : ∀ a b → U (a ↑ˡ n) (b ↑ˡ n) ≈ I a b
    ll a b = reflexive (P.trans (vcat-↑ˡ (hcat I C) (hcat Z I) a (b ↑ˡ n)) (hcat-↑ˡ I C a b))
    rr : ∀ x y → U (k ↑ʳ x) (k ↑ʳ y) ≈ I x y
    rr x y = reflexive (P.trans (vcat-↑ʳ (hcat I C) (hcat Z I) x (k ↑ʳ y)) (hcat-↑ʳ (Z {n} {k}) I x y))
    above : ∀ a y → (a ↑ˡ n) < (k ↑ʳ y)
    above a y = P.subst₂ ℕ._<_ (P.sym (FP.toℕ-↑ˡ a n)) (P.sym (FP.toℕ-↑ʳ k y)) (NP.<-≤-trans (FP.toℕ<n a) (NP.m≤m+n k _))

det-ut : ∀ {k n} (P : Matrix k k) (C : Matrix k n) (S : Matrix n n) → det (ut P C S) ≈ det P * det S
det-ut {k} {n} P C S = begin
  det (ut P C S)
    ≈⟨ det-cong (vcat-cong {A = hcat P C} (λ _ _ → refl) (factor S)) ⟩
  det (vcat (hcat P C) (S · hcat Z I))
    ≈⟨ det-bottom (hcat P C) S (hcat Z I) ⟩
  det S * det (ut P C I)
    ≈⟨ *-congˡ (trans (sym (det-transpose (ut P C I))) (det-cong (λ i j → reflexive (block-transpose P C Z I i j)))) ⟩
  det S * det (vcat (hcat Pᵀ Z) lower)
    ≈⟨ *-congˡ (det-cong (vcat-cong {B = lower} top (λ _ _ → refl))) ⟩
  det S * det (vcat (Pᵀ · I0) lower)
    ≈⟨ *-congˡ (det-top Pᵀ I0 lower) ⟩
  det S * (det Pᵀ * det (vcat I0 lower))
    ≈⟨ *-congˡ (*-cong (det-transpose P) (trans (det-cong back) (trans (det-transpose (ut I C I)) (det-unit C)))) ⟩
  det S * (det P * 1#)
    ≈⟨ trans (*-congˡ (*-identityʳ _)) (*-comm _ _) ⟩
  det P * det S ∎
  where
  Pᵀ : Matrix k k
  Pᵀ i j = P j i
  lower : Matrix n (k ℕ.+ n)
  lower = hcat (λ i j → C j i) (λ i j → I j i)
  I0 : Matrix k (k ℕ.+ n)
  I0 = hcat I (Z {k} {n})
  factor : ∀ {n} (S : Matrix n n) → hcat (Z {n} {k}) S ≋ (S · hcat Z I)
  factor S i j = sym (trans (·-hcat S Z I i j) (hcat-cong (times-zero S) (·-identityʳ S) i j))
  top : hcat Pᵀ (Z {k} {n}) ≋ (Pᵀ · I0)
  top i j = sym (trans (·-hcat Pᵀ I Z i j) (hcat-cong (·-identityʳ Pᵀ) (times-zero Pᵀ) i j))
  back : vcat I0 lower ≋ (λ i j → ut I C I j i)
  back i j = trans (vcat-cong {B = lower} (hcat-cong {B = Z {k} {n}} I-swap (λ _ _ → refl)) (λ _ _ → refl) i j)
    (sym (reflexive (block-transpose I C Z I i j)))

-- The block-lower-triangular case: det [P 0; C S] = det P · det S, by transposition.
det-lt : ∀ {k n} (P : Matrix k k) (C : Matrix n k) (S : Matrix n n) →
  det (vcat (hcat P (Z {k} {n})) (hcat C S)) ≈ det P * det S
det-lt {k} {n} P C S = trans (sym (det-transpose (vcat (hcat P (Z {k} {n})) (hcat C S))))
  (trans (det-cong (λ i j → reflexive (block-transpose P (Z {k} {n}) C S i j)))
    (trans (det-ut (λ i j → P j i) (λ i j → C j i) (λ i j → S j i)) (*-cong (det-transpose P) (det-transpose S))))
