{-# OPTIONS --safe --without-K #-}
-- The general linear group over 𝔽_q: invertible matrices, their enumeration and cardinality (atg_11_2 §2 A).
--
-- `Invertible g` is defined algebraically: some h has g·h = h·g = I. It is equivalent to rank g = n (`invertible⇔rank`):
-- rank n gives a left inverse by `RowBasis.left-inverse`, the transpose gives a right inverse, and the two agree.
-- The rank of a matrix given by rows, `RankCount.rank`, equals the rank of the matrix `mat X` (`rank-toM`). Hence the
-- filter of the matrix enumeration by invertibility has length N n n n = ∏_{i<n}(qⁿ − qⁱ) (`gl-length`, via
-- `RankCountFull.gl-count`): one list entry per matrix.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.GeneralLinear {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Product.Base using (_,_; Σ; ∃; _×_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.RankStep isField inverse nontrivial using (row)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-same-kernel)
open import LinearAlgebra.RankCount isField inverse nontrivial using (len; toM)
import LinearAlgebra.RankCount isField inverse nontrivial as RC
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
open import LinearAlgebra.MatrixVec isField inverse nontrivial using (Mat; mat)

private
  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

  -- Every row of toM X is a row of X.
  rows→ : ∀ {m n} (X : Vec (V n) m) (i : Fin (len m)) → ∃ λ (j : Fin m) → ∀ c → toM X i c ≡ lookup (lookup X j) c
  rows→ [] ()
  rows→ {suc m} (x ∷ X) i with splitAt (len m) i
  ... | inj₁ i′ with rows→ X i′
  ...   | j , h = Fin.suc j , h
  rows→ {suc m} (x ∷ X) i | inj₂ k = Fin.zero , λ c → refl

  stack-L : ∀ {a b n} (U : Matrix a n) (W : Matrix b n) (x : Fin a) → stackM U W (x ↑ˡ b) ≡ U x
  stack-L {a} {b} U W x = cong [ U , W ] (FP.splitAt-↑ˡ a x b)

  stack-R : ∀ {a b n} (U : Matrix a n) (W : Matrix b n) (y : Fin b) → stackM U W (a ↑ʳ y) ≡ W y
  stack-R {a} {b} U W y = cong [ U , W ] (FP.splitAt-↑ʳ a b y)

  -- Every row of X is a row of toM X.
  rows← : ∀ {m n} (X : Vec (V n) m) (j : Fin m) → ∃ λ (i : Fin (len m)) → ∀ c → lookup (lookup X j) c ≡ toM X i c
  rows← {suc m} (x ∷ X) Fin.zero = (len m ↑ʳ Fin.zero) , λ c → sym (cong (λ r → r c) (stack-R (toM X) (row (lookup x)) Fin.zero))
  rows← {suc m} (x ∷ X) (Fin.suc j) with rows← X j
  ... | i , h = (i ↑ˡ 1) , λ c → trans (h c) (sym (cong (λ r → r c) (stack-L (toM X) (row (lookup x)) i)))

-- The matrix whose i-th row is the i-th entry of X.
matR : ∀ {m n} → Vec (V n) m → Matrix m n
matR X i j = lookup (lookup X i) j

-- The rank of the stacked rows equals the rank of the row-list matrix.
rank-toM : ∀ {m n} (X : Vec (V n) m) → RC.rank X ≡ Solve.rank (matR X)
rank-toM X = rank-same-kernel (toM X) (matR X)
  (λ x k j → let i , h = rows← X j in trans (dot-congˡ _ _ x h) (k i))
  (λ x k i → let j , h = rows→ X i in trans (dot-congˡ _ _ x h) (k j))

-- Invertible matrices.
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; _ᵀ; rank-identity; rank-cong; rank≤columns; rank-transpose)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right; Id-sym; ∙-transpose)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (left-inverse)

Invertible : ∀ {n} → Matrix n n → Set
Invertible {n} g = ∃ λ (h : Matrix n n) → (g ∙ h ≈ Id n) × (h ∙ g ≈ Id n)

invertible⇒rank : ∀ {n} (g : Matrix n n) → Invertible g → Solve.rank g ≡ n
invertible⇒rank {n} g (h , gh , hg) = NP.≤-antisym (rank≤columns g)
  (NP.≤-trans (NP.≤-reflexive (sym (rank-identity n))) (NP.≤-trans (NP.≤-reflexive (rank-cong (≈-sym gh))) (Product.rank-productʳ g h)))

private
  nullity-zero : ∀ {n} (g : Matrix n n) → Solve.rank g ≡ n → Solve.nullity g ≡ 0
  nullity-zero {n} g r = NP.+-cancelˡ-≡ n _ _ (trans (cong (_+ Solve.nullity g) (sym r)) (trans (Solve.rank-nullity g) (sym (NP.+-identityʳ n))))

rank⇒invertible : ∀ {n} (g : Matrix n n) → Solve.rank g ≡ n → Invertible g
rank⇒invertible {n} g r = G , ≈-trans (∙-congʳ g G≈) gGt , proj₂ GL
  where
  GL : Σ (Matrix n n) (λ G → (G ∙ g) ≈ Id n)
  GL = left-inverse g (nullity-zero g r)
  G = proj₁ GL
  rT : Solve.rank (g ᵀ) ≡ n
  rT = trans (rank-transpose g) r
  GTL : Σ (Matrix n n) (λ G′ → (G′ ∙ (g ᵀ)) ≈ Id n)
  GTL = left-inverse (g ᵀ) (nullity-zero (g ᵀ) rT)
  Gt = proj₁ GTL
  -- g·Gtᵀ = (Gt·gᵀ)ᵀ = Iᵀ = I.
  gGt : g ∙ (Gt ᵀ) ≈ Id n
  gGt = ≈-trans (≈-sym (∙-transpose Gt (g ᵀ))) (≈-trans (λ i j → rank-sym-aux i j) (Id-sym n))
    where
    rank-sym-aux : ∀ i j → ((Gt ∙ (g ᵀ)) ᵀ) i j ≡ (Id n ᵀ) i j
    rank-sym-aux i j = proj₂ GTL j i
  -- G = G·(g·Gtᵀ) = (G·g)·Gtᵀ = Gtᵀ.
  G≈ : G ≈ Gt ᵀ
  G≈ = ≈-trans (≈-sym (Id-right G)) (≈-trans (∙-congʳ G (≈-sym gGt)) (≈-trans (≈-sym (∙-assoc G g (Gt ᵀ))) (≈-trans (∙-congˡ (Gt ᵀ) (proj₂ GL)) (Id-left′))))
    where
    Id-left′ : (Id n ∙ (Gt ᵀ)) ≈ (Gt ᵀ)
    Id-left′ = Id-left (Gt ᵀ)

invertible⇔rank : ∀ {n} (g : Matrix n n) → (Invertible g → Solve.rank g ≡ n) × (Solve.rank g ≡ n → Invertible g)
invertible⇔rank g = invertible⇒rank g , rank⇒invertible g

-- Enumeration: the matrices of full rank, one entry per matrix.
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; filterᵇ; length)
open import Relation.Nullary using (Dec; does; yes; no)
open import Counting.Finite using (indicator)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.Finite using (total-one)
open import Probability.ListTotals using (total-filterᵇ)
import Probability.Finite as PF
open import LinearAlgebra.ImageCount isField inverse nontrivial using (space)

GLs : ∀ n → List (Vec (V n) n)
GLs n = filterᵇ (λ X → does (Solve.rank (matR X) NP.≟ n)) (PF.Finite.elements (PF.vectors (space n) n))

private
  true⇒ : ∀ {A : Set} (d : Dec A) → does d ≡ true → A
  true⇒ (yes a) _ = a
  true⇒ (no _) ()

  ⇒true : ∀ {A : Set} (d : Dec A) → A → does d ≡ true
  ⇒true (yes _) _ = refl
  ⇒true (no ¬a) a = Data.Empty.⊥-elim (¬a a)
    where import Data.Empty

-- X is in the list exactly when it is invertible.
GL-member : ∀ n (X : Vec (V n) n) → (does (Solve.rank (matR X) NP.≟ n) ≡ true → Invertible (matR X)) × (Invertible (matR X) → does (Solve.rank (matR X) NP.≟ n) ≡ true)
GL-member n X = (λ e → rank⇒invertible (matR X) (true⇒ (Solve.rank (matR X) NP.≟ n) e)) , (λ i → ⇒true (Solve.rank (matR X) NP.≟ n) (invertible⇒rank (matR X) i))

-- |GL_n| = N n n n.
gl-length : ∀ n → length (GLs n) ≡ RC.N n n n
gl-length n = trans (sym (total-one (GLs n)))
  (trans (total-filterᵇ p (λ _ → 1) xs) (total-cong {g = λ X → if p X then 1 else 0} {h = λ X → indicator (does (RC.rank X NP.≟ n))}
      (λ X → cong (λ r → indicator (does (r NP.≟ n))) (sym (rank-toM X))) xs))
  where
  xs = PF.Finite.elements (PF.vectors (space n) n)
  p : Vec (V n) n → Bool
  p X = does (Solve.rank (matR X) NP.≟ n)

-- |GL_n| = ∏_{i<n} (qⁿ − qⁱ) over ℤ.
open import Data.Integer.Base using (+_)
open import LinearAlgebra.RankCountClosed isField inverse nontrivial using (F)
open import LinearAlgebra.RankCountFull isField inverse nontrivial using (gl-count)

gl-card : ∀ n → + (length (GLs n)) ≡ F n n
gl-card n = trans (cong +_ (gl-length n)) (gl-count n)
