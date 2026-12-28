{-# OPTIONS --safe --without-K #-}
-- Appending one row changes rank by zero or one.
--
-- Over a finite field, for A : m × n and a row r, write [A; r] for A with r appended (`Matrix.Concat.vcat`).
--   `step-same`: if r is a combination of the rows of A, rank [A; r] = rank A;
--   `step-up`: otherwise rank [A; r] = rank A + 1.
-- With `ImageCount.image-count` (the row space of A has q^rank A elements) this gives the recursion for the number
-- of m × n matrices of rank R: N(m+1, R) = q^R N(m, R) + (qⁿ − q^{R−1}) N(m, R−1) (atg_11 §6; counting over matrix
-- enumerations is not formalized here).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankStep {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤∧≢⇒<; +-comm; ≤-reflexive; +-cancelʳ-≤; +-monoʳ-≤)
open import Data.Product.Base using (proj₁)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Function.Bundles using (module Equivalence)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (rank-equality⇔factors; stack-kernel)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-stack)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank≤columns; rank-transpose; _ᵀ)

-- A single row as a 1 × n matrix.
row : ∀ {n} → Row n → Matrix 1 n
row r _ = r

private
  rank-row : ∀ {n} (r : Row n) → Solve.rank (row r) ≤ 1
  rank-row r = ≤-trans (≤-reflexive (sym (rank-transpose (row r)))) (rank≤columns (row r ᵀ))

  inclusion : ∀ {m n} (A : Matrix m n) (r : Row n) → Solve.rank A ≤ Solve.rank (vcat A (row r))
  inclusion A r = +-cancelʳ-≤ (Solve.nullity (vcat A (row r))) (Solve.rank A) (Solve.rank (vcat A (row r)))
    (≤-trans (+-monoʳ-≤ (Solve.rank A)
      (nullity-mono (vcat A (row r)) A (λ v k → proj₁ (Equivalence.to (stack-kernel A (row r) v) k))))
      (≤-reflexive (trans (Solve.rank-nullity A) (sym (Solve.rank-nullity (vcat A (row r)))))))

step-same : ∀ {m n} (A : Matrix m n) (r : Row n) → Factors (row r) A → Solve.rank (vcat A (row r)) ≡ Solve.rank A
step-same A r f = Equivalence.from (rank-equality⇔factors A (row r)) f

step-up : ∀ {m n} (A : Matrix m n) (r : Row n) → ¬ Factors (row r) A → Solve.rank (vcat A (row r)) ≡ suc (Solve.rank A)
step-up A r nf = ≤-antisym upper lower
  where
  upper : Solve.rank (vcat A (row r)) ≤ suc (Solve.rank A)
  upper = ≤-trans (rank-stack A (row r)) (≤-trans (Data.Nat.Properties.+-monoʳ-≤ (Solve.rank A) (rank-row r)) (≤-reflexive (+-comm (Solve.rank A) 1)))
  lower : suc (Solve.rank A) ≤ Solve.rank (vcat A (row r))
  lower = ≤∧≢⇒< (inclusion A r) (λ e → nf (Equivalence.to (rank-equality⇔factors A (row r)) (sym e)))

------------------------------------------------------------------------
-- The row space of A has q^rank A elements: rows b in the row space are the values Aᵀ c (`row-space-iff`), and the
-- image of Aᵀ has q^rank Aᵀ = q^rank A elements (`row-space-count`, from `ImageCount.image-count`).

open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; Σ[_]; module Fibres)
open import Counting.Finite using (indicator)
open import Data.Vec.Base using (lookup)
open import Relation.Nullary using (does)
open import Data.Product.Base using (_,_; Σ)
open import Data.Fin.Base using () renaming (zero to f0)
open import Function.Bundles using (_⇔_; mk⇔)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)

row-space-iff : ∀ {m n} (A : Matrix m n) (b : V n) → Fibres.Reachable (A ᵀ) b ⇔ Factors (row (lookup b)) A
row-space-iff A b = mk⇔
  (λ (c , s) → (λ _ → c) , λ _ j → trans (sym (s j)) (dot-sym (λ i → A i j) c))
  (λ (F , e) → F f0 , λ j → trans (dot-sym (λ i → A i j) (F f0)) (sym (e f0 j)))

row-space-count : ∀ {m n} (A : Matrix m n) → Σ[ n ] (λ b → indicator (does (Fibres.reach? (A ᵀ) b))) ≡ q ℕ.^ Solve.rank A
row-space-count A = trans (Fibres.image-count (A ᵀ)) (cong (q ℕ.^_) (rank-transpose A))

------------------------------------------------------------------------
-- Counting the rows that keep or raise the rank of a fixed A:
--   #{r | rank [A; r] = rank A} = q^rank A   (`count-same`),
--   #{r | rank [A; r] = rank A + 1} + q^rank A = qⁿ   (`count-up`).

open import Data.Nat.Base using (_∸_)
import Data.Nat.Properties as NP
open import Relation.Nullary using (Dec; yes; no)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (space; size-space)
import Probability.Finite as PF
open import Probability.FixedWeight using (total; total-+)

private
  stacked-rank : ∀ {m n} → Matrix m n → V n → ℕ
  stacked-rank A b = Solve.rank (vcat A (row (lookup b)))


open import Data.Product.Base using (_×_; proj₂)
import Data.Sum.Base
import Data.Empty
import Data.List.Base

-- Pointwise indicators.
private
  ind-same : ∀ {m n} (A : Matrix m n) b →
    indicator (does (stacked-rank A b NP.≟ Solve.rank A)) ≡ indicator (does (Fibres.reach? (A ᵀ) b))
  ind-same A b = go (Fibres.reach? (A ᵀ) b) (stacked-rank A b NP.≟ Solve.rank A)
    where
    go : (r : Dec (Fibres.Reachable (A ᵀ) b)) (d : Dec (stacked-rank A b ≡ Solve.rank A)) → indicator (does d) ≡ indicator (does r)
    go (yes _) (yes _) = refl
    go (yes rch) (no ne) = Data.Empty.⊥-elim (ne (step-same A (lookup b) (Equivalence.to (row-space-iff A b) rch)))
    go (no _) (no _) = refl
    go (no nr) (yes e) = Data.Empty.⊥-elim (NP.1+n≢n (sym (trans (sym e) (step-up A (lookup b) (λ f → nr (Equivalence.from (row-space-iff A b) f))))))

count-same : ∀ {m n} (A : Matrix m n) → Σ[ n ] (λ b → indicator (does (stacked-rank A b NP.≟ Solve.rank A))) ≡ q ℕ.^ Solve.rank A
count-same {n = n} A = trans (PF.Finite.sum-cong (space n) (ind-same A)) (row-space-count A)

private
  ind-up-same : ∀ {m n} (A : Matrix m n) b →
    indicator (does (stacked-rank A b NP.≟ suc (Solve.rank A))) + indicator (does (stacked-rank A b NP.≟ Solve.rank A)) ≡ 1
  ind-up-same A b = go (Fibres.reach? (A ᵀ) b) (stacked-rank A b NP.≟ suc (Solve.rank A)) (stacked-rank A b NP.≟ Solve.rank A)
    where
    same = λ rch → step-same A (lookup b) (Equivalence.to (row-space-iff A b) rch)
    up = λ nr → step-up A (lookup b) (λ f → nr (Equivalence.from (row-space-iff A b) f))
    go : Dec (Fibres.Reachable (A ᵀ) b) → (u : Dec (stacked-rank A b ≡ suc (Solve.rank A))) (s : Dec (stacked-rank A b ≡ Solve.rank A)) →
      indicator (does u) + indicator (does s) ≡ 1
    go _ (no _) (yes _) = refl
    go _ (yes _) (no _) = refl
    go _ (yes e₁) (yes e₂) = Data.Empty.⊥-elim (NP.1+n≢n (trans (sym e₁) e₂))
    go (yes rch) (no _) (no ns) = Data.Empty.⊥-elim (ns (same rch))
    go (no nr) (no nu) (no _) = Data.Empty.⊥-elim (nu (up nr))

count-up : ∀ {m n} (A : Matrix m n) →
  Σ[ n ] (λ b → indicator (does (stacked-rank A b NP.≟ suc (Solve.rank A)))) + q ℕ.^ Solve.rank A ≡ q ℕ.^ n
count-up {n = n} A =
  trans (cong (Σ[ n ] (λ b → indicator (does (stacked-rank A b NP.≟ suc (Solve.rank A)))) +_) (sym (count-same A)))
  (trans (sym (total-+ _ _ (PF.Finite.elements (space n))))
  (trans (PF.Finite.sum-cong (space n) (ind-up-same A))
  (trans (PF.Finite.sum-one (space n)) (size-space n))))

-- The number of rows taking A to rank R, by cases.
inner-same : ∀ {m n} (A : Matrix m n) R → Solve.rank A ≡ R →
  Σ[ n ] (λ b → indicator (does (stacked-rank A b NP.≟ R))) ≡ q ℕ.^ R
inner-same A R refl = count-same A

inner-up : ∀ {m n} (A : Matrix m n) R → suc (Solve.rank A) ≡ R →
  Σ[ n ] (λ b → indicator (does (stacked-rank A b NP.≟ R))) + q ℕ.^ Solve.rank A ≡ q ℕ.^ n
inner-up A R refl = count-up A

inner-zero : ∀ {m n} (A : Matrix m n) R → ¬ (Solve.rank A ≡ R) → ¬ (suc (Solve.rank A) ≡ R) →
  Σ[ n ] (λ b → indicator (does (stacked-rank A b NP.≟ R))) ≡ 0
inner-zero {n = n} A R ne₁ ne₂ = trans (PF.Finite.sum-cong (space n) zero-at) (total-zero (PF.Finite.elements (space n)))
  where
  total-zero : ∀ {X : Set} (xs : Data.List.Base.List X) → total (λ _ → 0) xs ≡ 0
  total-zero Data.List.Base.[] = refl
  total-zero (x Data.List.Base.∷ xs) = total-zero xs
  zero-at : ∀ b → indicator (does (stacked-rank A b NP.≟ R)) ≡ 0
  zero-at b = go (Fibres.reach? (A ᵀ) b) (stacked-rank A b NP.≟ R)
    where
    go : Dec (Fibres.Reachable (A ᵀ) b) → (d : Dec (stacked-rank A b ≡ R)) → indicator (does d) ≡ 0
    go _ (no _) = refl
    go (yes rch) (yes e) = Data.Empty.⊥-elim (ne₁ (trans (sym (step-same A (lookup b) (Equivalence.to (row-space-iff A b) rch))) e))
    go (no nr) (yes e) = Data.Empty.⊥-elim (ne₂ (trans (sym (step-up A (lookup b) (λ f → nr (Equivalence.from (row-space-iff A b) f)))) e))
