{-# OPTIONS --safe --without-K #-}
-- Inertia of three matrices, computed by `Matrix.SignedLDL.signed`.
module Matrix.SignedLDLExample where

open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.LDLDecisionExample using (B; B-sym; C; C-sym; D; D-sym)
open import Matrix.SignedLDLInertia

-- [[0,1],[1,0]]: the leading entry is zero.
_ : inertia B B-sym ≡ (1 , 1 , 0)
_ = refl

-- [[2,3],[3,4]].
_ : inertia C C-sym ≡ (1 , 1 , 0)
_ = refl

-- diag(1,−1,0).
_ : inertia D D-sym ≡ (1 , 1 , 1)
_ = refl
