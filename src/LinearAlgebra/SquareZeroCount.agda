{-# OPTIONS --safe --without-K #-}
-- The number of square-zero matrices of rank L (atg_11 §6, N_{M,L}): the bijection with pairs (E, W).
--
-- Every X with X·X = 0 and rank X = L is C·E with E the reduced echelon matrix of its row space (a shape in `RREF M L`),
-- C = X·S_E (S_E the right inverse of `ReducedEchelon.Rows`), and E·C = 0 (`FactoredSquareZero`). Writing C = Wᵀ with W ∈ (𝔽_q^M)^L,
-- X ↔ (E, W) is a bijection between S and the pairs with rows of W in ker E and rank W = L (`bijection-sum`), by
-- `Counting.PartialBijectionSum`. The right-hand side is counted by `KernelRowCount`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc)
import Data.Nat.Base
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; V; space)
open import LinearAlgebra.KernelCount isField inverse using (kernel?)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; _ᵀ; rank-cong; rank-transpose; rank≤columns)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-right)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (left-inverse)
open import LinearAlgebra.GeneralLinear isField inverse nontrivial using (matR)
open import LinearAlgebra.MatrixVec isField inverse nontrivial using (Mat; mat; unmat; mat-unmat; unmat-mat; unmat-cong)
open import LinearAlgebra.SquareZero isField inverse nontrivial using (SZ; SZ?)
open import LinearAlgebra.FactoredSquareZero isField inverse nontrivial
open import LinearAlgebra.ReducedEchelon isField nontrivial using (RREF; row)
open import LinearAlgebra.ReducedEchelon.Rows isField inverse nontrivial using (SE; E-SE; rank-row)
open import LinearAlgebra.ReducedEchelon.Search isField inverse nontrivial using (Same; find; find≡; find-same)

open CommutativeRing Field using (0#)

module _ (M L : ℕ) (d0 : RREF M L) where

  -- C = Wᵀ.
  Wt : Vec (V M) L → Matrix M L
  Wt W i l = lookup (lookup W l) i

  Pair : Set
  Pair = RREF M L × Vec (V M) L

  fmap : Pair → Mat M
  fmap (E , W) = unmat (Wt W ∙ row E)

  rowsKer? : ∀ (E : RREF M L) (W : Vec (V M) L) → Dec (∀ l → Kernel (row E) (lookup (lookup W l)))
  rowsKer? E W = all? (λ l → kernel? (row E) (lookup (lookup W l)))

  rank? : ∀ (W : Vec (V M) L) → Dec (Solve.rank (matR W) ≡ L)
  rank? W = Solve.rank (matR W) NP.≟ L

  qB : Pair → Bool
  qB (E , W) = does (rowsKer? E W) ∧ does (rank? W)

  pA : Mat M → Bool
  pA X = does (SZ? L X)

  hmap : Mat M → Pair
  hmap X = E′ , tabulate (λ l → tabulate (λ j → (mat X ∙ SE E′) j l))
    where E′ = find d0 (mat X)

  private
    and-true : ∀ a b → (a ∧ b) ≡ true → a ≡ true × b ≡ true
    and-true true true _ = refl , refl

    true⇒ : ∀ {A : Set} (d : Dec A) → does d ≡ true → A
    true⇒ (yes a) _ = a
    true⇒ (no _) ()

    ⇒true : ∀ {A : Set} (d : Dec A) → A → does d ≡ true
    ⇒true (yes _) _ = refl
    ⇒true (no ¬a) a = Data.Empty.⊥-elim (¬a a)
      where import Data.Empty

    vec-ext : ∀ {k} {A : Set} {x y : Vec A k} → (∀ i → lookup x i ≡ lookup y i) → x ≡ y
    vec-ext {x = x} {y} e = trans (sym (tabulate∘lookup x)) (trans (tabulate-cong e) (tabulate∘lookup y))

    nullity-zero : ∀ {m n} (A : Matrix m n) → Solve.rank A ≡ n → Solve.nullity A ≡ 0
    nullity-zero {n = n} A r = NP.+-cancelˡ-≡ n _ _ (trans (cong (λ t → t Data.Nat.Base.+ Solve.nullity A) (sym r)) (trans (Solve.rank-nullity A) (sym (NP.+-identityʳ n))))

  -- A left inverse of Wᵀ when rank W = L.
  Lc-of : ∀ (W : Vec (V M) L) → Solve.rank (matR W) ≡ L → Σ (Matrix L M) (λ Lc → Lc ∙ Wt W ≈ Id L)
  Lc-of W rk = left-inverse (Wt W) (nullity-zero (Wt W) (trans (rank-transpose (matR W)) rk))

  SZ-intro : ∀ (Y : Mat M) (X : Matrix M M) → mat Y ≈ X → (∀ i j → (X ∙ X) i j ≡ 0#) → Solve.rank X ≡ L → SZ L Y
  SZ-intro Y X e sz rk = (λ i j → trans (trans (∙-congˡ (mat Y) e i j) (∙-congʳ X e i j)) (sz i j)) , trans (rank-cong e) rk

  SZ-elim : ∀ (Y : Mat M) → SZ L Y → (∀ i j → (mat Y ∙ mat Y) i j ≡ 0#) × Solve.rank (mat Y) ≡ L
  SZ-elim Y s = s

  -- (E, W) with rows of W in ker E and rank W = L gives a square-zero matrix of rank L.
  qp : ∀ b → qB b ≡ true → pA (fmap b) ≡ true
  qp (E , W) qb = ⇒true (SZ? L (fmap (E , W))) (SZ-intro (fmap (E , W)) X′ (mat-unmat X′) sz rk)
    where
    ker = true⇒ (rowsKer? E W) (proj₁ (and-true _ _ qb))
    rkW = true⇒ (rank? W) (proj₂ (and-true _ _ qb))
    Lc = proj₁ (Lc-of W rkW)
    LcC = proj₂ (Lc-of W rkW)
    X′ : Matrix M M
    X′ = Wt W ∙ row E
    EC : ∀ i l → (row E ∙ Wt W) i l ≡ 0#
    EC i l = ker l i
    sz : ∀ i j → (X′ ∙ X′) i j ≡ 0#
    sz = square-zero⇐ (Wt W) (row E) Lc (SE E) LcC (E-SE E) EC
    rk : Solve.rank X′ ≡ L
    rk = rank-CE (Wt W) (row E) Lc (SE E) LcC (E-SE E)

  -- The left inverse property: (E, W) is recovered from X = Wᵀ·E.
  hf : ∀ b → qB b ≡ true → hmap (fmap b) ≡ b
  hf (E , W) qb = trans (cong (λ E″ → E″ , tabulate (λ l → tabulate (λ j → (mat Y ∙ SE E″) j l))) fe) (cong (E ,_) wEq)
    where
    ker = true⇒ (rowsKer? E W) (proj₁ (and-true _ _ qb))
    rkW = true⇒ (rank? W) (proj₂ (and-true _ _ qb))
    Lc = proj₁ (Lc-of W rkW)
    LcC = proj₂ (Lc-of W rkW)
    X′ : Matrix M M
    X′ = Wt W ∙ row E
    Y : Mat M
    Y = fmap (E , W)
    e : mat Y ≈ X′
    e = mat-unmat X′
    same : Same (mat Y) E
    same = ((Wt W) , (λ i j → e i j)) , (Lc , (λ i j → sym (trans (∙-congʳ Lc e i j) (LcX (Wt W) (row E) Lc (SE E) LcC (E-SE E) i j))))
    fe : find d0 (mat Y) ≡ E
    fe = find≡ d0 (mat Y) E same
    wEq : tabulate (λ l → tabulate (λ j → (mat Y ∙ SE E) j l)) ≡ W
    wEq = vec-ext (λ l → trans (lookup∘tabulate _ l) (vec-ext (λ j → trans (lookup∘tabulate _ j)
      (trans (∙-congˡ (SE E) e j l) (XSE (Wt W) (row E) Lc (SE E) LcC (E-SE E) j l)))))
