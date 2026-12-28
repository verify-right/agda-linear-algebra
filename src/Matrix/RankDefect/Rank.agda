{-# OPTIONS --safe --without-K #-}
-- Rank defect certificates and rank over a finite field.
--
--   Defect r A B  ⇔  rank (A − B) ≤ r.
--
-- (⇒) `defect⇒rank≤` : a factorisation A − B = X·Y through r columns gives
--      rank (A − B) ≤ r by `LinearAlgebra.RankSum.rank-through`.
-- (⇐) `rank≤⇒defect` : the rank factorisation A − B = C·E through
--      k = rank (A − B) columns (`LinearAlgebra.RankTranspose.Split`), padded
--      with zero columns to r ≥ k (`defect-mono`).
-- Both directions are constructive; the field is a finite field 𝔽_q with
-- inverses, as in agda-linear-algebra.  Over a general commutative ring only
-- `Defect` is available (`Matrix.RankDefect.Core`).
--
-- Corollary `rank-sub-subadditive`: rank (A − C) ≤ rank (A − B) + rank (B − C),
-- obtained from `defect-trans` with no new rank argument.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Matrix.RankDefect.Rank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-cong; module Split)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.RankCertificate isField inverse nontrivial using (certificate; check)
open import Matrix.RankDefect.Core Field
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-refl)

defect⇒rank≤ : ∀ {m n r} {A B : Matrix m n} → Defect r A B → Solve.rank (A ⊟ B) ≤ r
defect⇒rank≤ {A = A} {B} (X , Y , e) =
  ≤-trans (≤-reflexive (rank-cong e)) (rank-through X Y)

rank≤⇒defect : ∀ {m n r} {A B : Matrix m n} → Solve.rank (A ⊟ B) ≤ r → Defect r A B
rank≤⇒defect {A = A} {B} le =
  defect-mono (≤-trans (≤-reflexive (sym (check (certificate (A ⊟ B))))) le)
    (Split.C (A ⊟ B) , Split.E (A ⊟ B) , Split.A≡CE (A ⊟ B))

rank-sub-subadditive : ∀ {m n} (A B C : Matrix m n) →
  Solve.rank (A ⊟ C) ≤ Solve.rank (A ⊟ B) ℕ.+ Solve.rank (B ⊟ C)
rank-sub-subadditive A B C =
  defect⇒rank≤ (defect-trans (rank≤⇒defect {A = A} {B} ≤-refl) (rank≤⇒defect {A = B} {C} ≤-refl))
