{-# OPTIONS --safe --without-K #-}
-- Arithmetic tensor geometry, preceding Theorem 2.1.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
-- Deleting unused coordinates leaves repeated rows and columns of I.
-- Conversely, fixing the two internal assignments recovers I.
module Matrix.SharedIdentityRank where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Product.Base using (proj₂; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; subst)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.RationalAMGM using (qsum-cong)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.RationalRankCompute using (rank-of)
open import Arithmetic.RationalRankMono using (mono; rank-cong; rank-reindex)
open import Arithmetic.RationalRankEntry using (rank-identity)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (I; _·_; _≋_; ·-assoc)
open import Matrix.SharedIdentity using (Embedding; module Blocks)
open Embedding

module _ {a b m n r : ℕ} (L : Embedding (a * r) m) (R : Embedding (b * r) n) where
  private module S = Blocks {a} {b} {m} {n} {r} L R

  shared-rank : Fin a → Fin b → Rank S.shared r
  shared-rank u v = conclude (rank-of S.shared) (rank-of S.grouped)
    where
    X = λ i p → I (at L p) i
    Y = λ q j → I (at R q) j
    pad : S.shared ≋ (X · S.grouped) · Y
    pad i j = trans (qsum-cong (λ p → Q.*-comm ((S.grouped · Y) p j) (X i p)))
      (sym (·-assoc X S.grouped Y i j))
    open import Data.Product.Base using (Σ)
    conclude : Σ ℕ (Rank S.shared) → Σ ℕ (Rank S.grouped) → Rank S.shared r
    conclude (s , rs) (t , rt) = subst (Rank S.shared) (≤-antisym
      (≤-trans (mono X S.grouped Y rt (rank-cong pad rs))
        (rank-reindex (λ x → proj₂ (remQuot {a} r x)) (λ y → proj₂ (remQuot {b} r y))
          I (rank-identity r) rt))
      (rank-reindex (S.row u) (S.col v) S.shared rs
        (rank-cong (λ i j → sym (S.shared-block u v i j)) (rank-identity r)))) rs
