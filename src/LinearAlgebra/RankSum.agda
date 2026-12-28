{-# OPTIONS --safe --without-K #-}
-- Subadditivity of rank over a finite field 𝔽_q.
--   * `rank-stack`:   rank [A;C] ≤ rank A + rank C (submodularity against the empty matrix);
--   * `rank-add`:     rank (A + B) ≤ rank A + rank B (ker [A;B] ⊆ ker (A + B));
--   * `rank-through`: rank (X·Y) ≤ k when X has k columns;
--   * `rank-banks`:   rank (B + ∑_{c<v} X_c·Y_c) ≤ rank B + v·k for X_c with k columns.
-- `rank-banks` is the rank count behind a two-bank retrieval bound m + v·r²: one bank of
-- rank ≤ m and v terms that each factor through r² coordinates.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankSum {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties
  using (≤-trans; ≤-reflexive; +-cancelˡ-≤; +-mono-≤; +-monoʳ-≤; n≤0⇒n≡0; +-assoc; +-comm; +-identityʳ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; dot-add; module Solve)
open CommutativeRing Field using (0#; semiring) renaming (_+_ to _⊞_; +-identityʳ to ⊞-identityʳ)
open import LinearAlgebra.Factorization isField _≟_ inverse using (factor)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-factor)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; rank≤columns; rank-transpose)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (same-kernel; submodular)

-- Entrywise sum of matrices.
open import Matrix.Addition semiring public using () renaming (_⊞_ to _+M_)

rank≤rows : ∀ {m n} (M : Matrix m n) → Solve.rank M ≤ m
rank≤rows M = subst (_≤ _) (rank-transpose M) (rank≤columns (M ᵀ))

rank-through : ∀ {a k b} (X : Matrix a k) (Y : Matrix k b) → Solve.rank (X ∙ Y) ≤ k
rank-through X Y = ≤-trans (Product.rank-productʳ X Y) (rank≤columns X)

private
  subst₂′ : ∀ {x x′ y y′ : ℕ} → x ≡ x′ → y ≡ y′ → x ≤ y → x′ ≤ y′
  subst₂′ refl refl le = le
  shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d))
    (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  empty : ∀ {n} → Matrix 0 n
  empty ()

  -- Stacking the empty matrix leaves the kernel unchanged.
  ν-empty : ∀ {a n} (X : Matrix a n) → Solve.nullity (vcat X empty) ≡ Solve.nullity X
  ν-empty X = same-kernel (vcat X empty) X
    (λ v k → proj₁ (Equivalence.to (stack-kernel X empty v) k))
    (λ v k → Equivalence.from (stack-kernel X empty v) (k , λ ()))

  ν-of-empty : ∀ {n} → Solve.nullity (empty {n}) ≡ n
  ν-of-empty {n} = trans (sym (cong (_+ Solve.nullity (empty {n})) (n≤0⇒n≡0 (rank≤rows (empty {n})))))
    (Solve.rank-nullity (empty {n}))

rank-stack : ∀ {a c n} (A : Matrix a n) (C : Matrix c n) →
  Solve.rank (vcat A C) ≤ Solve.rank A + Solve.rank C
rank-stack {n = n} A C = +-cancelˡ-≤ (νA + νC) _ _ (subst₂′ left right
    (+-mono-≤ (≤-reflexive (refl {x = rAC})) sub))
  where
  rA = Solve.rank A
  rC = Solve.rank C
  rAC = Solve.rank (vcat A C)
  νA = Solve.nullity A
  νC = Solve.nullity C
  νAC = Solve.nullity (vcat A C)
  -- νA + νC ≤ νAC + n.
  sub : νA + νC ≤ νAC + n
  sub = subst₂′ (cong₂ _+_ (ν-empty A) (ν-empty C)) (cong₂ _+_ (ν-empty (vcat A C)) ν-of-empty)
    (submodular A C empty)
  left : rAC + (νA + νC) ≡ (νA + νC) + rAC
  left = +-comm rAC _
  -- rAC + (νAC + n) = n + n = (rA + νA) + (rC + νC) = (νA + νC) + (rA + rC).
  right : rAC + (νAC + n) ≡ (νA + νC) + (rA + rC)
  right = trans (sym (+-assoc rAC νAC n)) (trans (cong (_+ n) (Solve.rank-nullity (vcat A C)))
    (trans (cong₂ _+_ (sym (Solve.rank-nullity A)) (sym (Solve.rank-nullity C)))
    (trans (shuffle rA νA rC νC) (+-comm (rA + rC) (νA + νC)))))

rank-add : ∀ {m n} (A B : Matrix m n) → Solve.rank (A +M B) ≤ Solve.rank A + Solve.rank B
rank-add A B = ≤-trans (rank-factor (vcat A B) (A +M B) (factor (vcat A B) (A +M B) inc)) (rank-stack A B)
  where
  inc : ∀ v → Kernel (vcat A B) v → Kernel (A +M B) v
  inc v k i = let (ka , kb) = Equivalence.to (stack-kernel A B v) k in
    trans (dot-add (A i) (B i) v) (trans (cong₂ _⊞_ (ka i) (kb i)) (⊞-identityʳ 0#))

private
  no-cols : ∀ {a} → Matrix a 0
  no-cols _ ()
  no-rows : ∀ {b} → Matrix 0 b
  no-rows ()

-- ∑_{c<v} X_c·Y_c.
terms : ∀ {v a k b} → (Fin v → Matrix a k) → (Fin v → Matrix k b) → Matrix a b
terms {zero} {a} {k} {b} X Y = no-cols {a} ∙ no-rows {b}   -- the zero matrix, as a product through Fin 0
terms {suc v} X Y = (X Fin.zero ∙ Y Fin.zero) +M terms (λ c → X (Fin.suc c)) (λ c → Y (Fin.suc c))
  where import Data.Fin.Base as Fin

rank-terms : ∀ {v a k b} (X : Fin v → Matrix a k) (Y : Fin v → Matrix k b) → Solve.rank (terms X Y) ≤ v * k
rank-terms {zero} {a} {k} {b} X Y = rank-through (no-cols {a}) (no-rows {b})
rank-terms {suc v} {k = k} X Y = ≤-trans (rank-add (X Fin.zero ∙ Y Fin.zero) (terms (λ c → X (Fin.suc c)) (λ c → Y (Fin.suc c))))
  (+-mono-≤ (rank-through (X Fin.zero) (Y Fin.zero)) (rank-terms (λ c → X (Fin.suc c)) (λ c → Y (Fin.suc c))))
  where import Data.Fin.Base as Fin

rank-banks : ∀ {v a k b} (B : Matrix a b) (X : Fin v → Matrix a k) (Y : Fin v → Matrix k b) →
  Solve.rank (B +M terms X Y) ≤ Solve.rank B + v * k
rank-banks B X Y = ≤-trans (rank-add B (terms X Y)) (+-monoʳ-≤ (Solve.rank B) (rank-terms X Y))
