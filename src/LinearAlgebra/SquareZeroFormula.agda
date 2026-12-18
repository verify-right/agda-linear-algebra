{-# OPTIONS --safe --without-K #-}
-- The number of square-zero matrices of rank L over 𝔽_q (atg_11 §6): N_{M,L}(q)·∏_{i<L}(q^L − q^i) = ∏_{i<L}(q^M − q^i)·∏_{i<L}(q^{M−L} − q^i).
--
-- By `SquareZeroCount` the square-zero matrices of rank L correspond to the pairs (E, W): E a reduced echelon matrix of height L
-- (`rref-count` of them, `GaussianBinomial`) and W ∈ (𝔽_q^M)^L with rows in ker E and rank L, of which there are
-- N L (M−L) L = ∏_{i<L}(q^{M−L} − q^i) (`KernelRowCount`, `RankCountFull.full-row`). With `grassmann-count`
-- (#Gr(L,M)·|GL_L| = ∏_{i<L}(q^M − q^i)) this is the division-free form of
--   N_{M,L} = |GL_M| / (|GL_{M−2L}| |GL_L| q^{L² + 2L(M−2L)}) = ∏(q^M − q^i)∏(q^{M−L} − q^i) / ∏(q^L − q^i).
-- (Checked numerically against brute force in experiments/qec/square_zero_count.py.) The hypothesis d0 : RREF M L (any shape
-- of height L, which exists iff L ≤ M) is the default value of the search `ReducedEchelon.Search.find`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroFormula {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; length; cartesianProduct)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Integer.Base as ℤ using (ℤ; +_; _*_)
open import Data.Nat.Base using (_∸_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space)
open import LinearAlgebra.RankCount isField inverse nontrivial using (N)
open import LinearAlgebra.RankCountClosed isField inverse nontrivial using (F)
open import LinearAlgebra.RankCountFull isField inverse nontrivial using (full-row)
open import LinearAlgebra.GeneralLinear isField inverse nontrivial using (matR)
open import LinearAlgebra.KernelRowCount isField inverse nontrivial using (kernel-rows-count)
open import LinearAlgebra.GaussianBinomial isField inverse nontrivial using (rref-count; grassmann-count; rref-cardinality)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (RREF; row)
open import LinearAlgebra.ReducedEchelon.Rows isField inverse nontrivial using (rank-row)
import Probability.Finite as PF
open import LinearAlgebra.ReducedEchelon.Enumeration (Fin q) (PF.fin q) using (all; _≟R_; once-all)
open import LinearAlgebra.SquareZeroCount isField inverse nontrivial
open import Counting.Finite using (indicator; does-⇔)
open import LinearAlgebra.SquareZero isField inverse nontrivial using (SZ?)
open import Probability.FixedWeight using (count; count-cong; total; total-cong)
open import Probability.ListTotals using (total-cartesian)
import Counting.PartialBijectionSum
import Counting.ProductOnce

-- The size of S as the number of pairs (E, W): sizeS = rref-count · N L (M−L) L.
module _ (m L : ℕ) (d0 : RREF (suc m) L) where
  private
    M = suc m
    FA = PF.vectors≡ (space M) M
    FW = PF.vectors≡ (space M) L
    xs = PF.Finite.elements FA
    Es = all M L
    Ws = PF.Finite.elements FW
    ys = cartesianProduct Es Ws
    module PO = Counting.ProductOnce (_≟R_ {M} {L}) (PF.Finite._≟_ FW)
    hf′ : ∀ b → qB M L d0 b ≡ true → hmap M L d0 (fmap M L d0 b) ≡ b
    hf′ = hf M L d0
    qp′ : ∀ b → qB M L d0 b ≡ true → pA M L d0 (fmap M L d0 b) ≡ true
    qp′ = qp M L d0
    pf′ : ∀ a → pA M L d0 a ≡ true → (fmap M L d0 (hmap M L d0 a) ≡ a) × (qB M L d0 (hmap M L d0 a) ≡ true)
    pf′ = pf M L d0
    module PB = Counting.PartialBijectionSum (PF.Finite._≟_ FA) PO._≟P_ (fmap M L d0) (hmap M L d0) (pA M L d0) (qB M L d0) hf′ qp′ pf′

    once′ : ∀ {A : Set} (F : PF.Finite (Relation.Binary.PropositionalEquality.setoid A)) (a : A) →
      count (λ y → does (PF.Finite._≟_ F y a)) (PF.Finite.elements F) ≡ 1
    once′ F a = trans (count-cong (λ y → PF.Finite.does-sym F y a) (PF.Finite.elements F)) (PF.Finite.once F a)

    ey : ∀ b → count (λ y → does (y PO.≟P b)) ys ≡ 1
    ey (E , W) = PO.count-product-once Es Ws (λ E′ → trans (count-cong (λ y → does-⇔ sym sym (y ≟R E′) (E′ ≟R y)) Es) (once-all M L E′)) (λ W′ → once′ FW W′) E W

  -- #S = Σ_{(E,W)} [W ∈ ker E, rank W = L].
  sizeS≡pairs : total (λ X → indicator (does (SZ? L X))) (PF.Finite.elements (PF.vectors≡ (space (suc m)) (suc m))) ≡ total (λ b → if qB M L d0 b then 1 else 0) ys
  sizeS≡pairs = PB.partial-bijection-sum (λ _ → 1) xs ys (λ a → once′ FA a) ey

  private
    ind-∧ : ∀ a b → (if (a ∧ b) then 1 else 0) ≡ (if a then (if b then 1 else 0) else 0)
    ind-∧ true b = refl
    ind-∧ false b = refl

    total-const : ∀ {X : Set} (c : ℕ) (zs : List X) → total (λ _ → c) zs ≡ length zs ℕ.* c
    total-const c Data.List.Base.[] = refl
    total-const c (z Data.List.Base.∷ zs) = cong (c ℕ.+_) (total-const c zs)

    ν≡ : ∀ (E : RREF M L) → Solve.nullity (row E) ≡ M ∸ L
    ν≡ E = trans (sym (NP.m+n∸m≡n L (Solve.nullity (row E)))) (cong (_∸ L) (trans (cong (ℕ._+ Solve.nullity (row E)) (sym (rank-row E))) (Solve.rank-nullity (row E))))

    c : ℕ
    c = N L (M ∸ L) L

    -- For fixed E the inner sum over W is N L (M−L) L.
    inner : ∀ E → total (λ W → if qB M L d0 (E , W) then 1 else 0) Ws ≡ c
    inner E = trans (total-cong (λ W → ind-∧ (does (rowsKer? M L d0 E W)) (does (rank? M L d0 W))) Ws)
      (trans (kernel-rows-count (row E) L L) (cong (λ ν → N L ν L) (ν≡ E)))

  sizeS-count : total (λ X → indicator (does (SZ? L X))) xs ≡ rref-count M L ℕ.* c
  sizeS-count = trans sizeS≡pairs (trans (total-cartesian (λ b → if qB M L d0 b then 1 else 0) Es Ws)
    (trans (total-cong inner Es) (trans (total-const c Es) (cong (ℕ._* c) (rref-cardinality M L)))))

  -- N_{M,L}·|GL_L| = ∏(q^M − q^i)·∏(q^{M−L} − q^i) over ℤ.
  square-zero-count : + (total (λ X → indicator (does (SZ? L X))) xs) * F L L ≡ F M L * F (M ∸ L) L
  square-zero-count = trans (cong (λ t → + t * F L L) sizeS-count)
    (trans (cong (_* F L L) (ZP.pos-* (rref-count M L) c))
      (trans (ring (+ rref-count M L) (+ c) (F L L))
        (cong₂ _*_ (grassmann-count M L) (full-row L (M ∸ L)))))
    where
    ring : ∀ a b f → (a * b) * f ≡ (a * f) * b
    ring = solve-∀

-- A reduced echelon shape of height L exists in M columns when L ≤ M: pivots first, then free zero columns.
open import Data.Vec.Base using (replicate)
open import LinearAlgebra.ReducedEchelon.Shape (Fin q) using (pivot; free) renaming ([] to nil)
open import Data.Nat.Base using (_+_; _≤_)

private
  idShape : ∀ L → RREF L L
  idShape zero = nil
  idShape (suc L) = pivot (idShape L)

  padShape : ∀ L j → RREF (L + j) L
  padShape L zero = subst (λ n → RREF n L) (sym (NP.+-identityʳ L)) (idShape L)
  padShape L (suc j) = subst (λ n → RREF n L) (sym (NP.+-suc L j)) (free (replicate L 𝟘) (padShape L j))

default-shape : ∀ L M → L ≤ M → RREF M L
default-shape L M le with NP.m≤n⇒∃[o]m+o≡n le
... | j , refl = padShape L j
