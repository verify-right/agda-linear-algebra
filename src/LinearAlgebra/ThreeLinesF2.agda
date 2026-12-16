{-# OPTIONS --safe --without-K #-}
-- Regression: three distinct lines in 𝔽₂², A = ⟨(1,0)⟩, B = ⟨(0,1)⟩, C = ⟨(1,1)⟩.
-- Ranks are computed by `refl`; intersection dimensions follow from Grassmann's formula
-- dim(U∩W) = dim U + dim W − dim(U+W), which is assumed here, not proved.
--   pairs: rank [A;B] = rank [A;C] = rank [B;C] = 2, so all pairwise intersections are 0;
--   sum:   rank [A;B;C] = 2;
--   dim(A∩(B+C)) = 1 + 2 − 2 = 1 while dim((A∩B)+(A∩C)) = 0,
-- so the three-subspace defect D = (A∩(B+C))/((A∩B)+(A∩C)) has dimension 1, matching
-- dim(A+B+C) = 3 − 0 + 0 − 1 = 2.
module LinearAlgebra.ThreeLinesF2 where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)

a b c : Fin 2 → F
a zero = i
a (suc _) = o
b zero = o
b (suc _) = i
c _ = i

private
  pair : (Fin 2 → F) → (Fin 2 → F) → Matrix 2 2
  pair x y zero = x
  pair x y (suc _) = y

  triple : Matrix 3 2
  triple zero = a
  triple (suc zero) = b
  triple (suc (suc _)) = c

  line : (Fin 2 → F) → Matrix 1 2
  line x _ = x

line-rank : Solve.rank (line a) ≡ 1
line-rank = refl

pair-AB : Solve.rank (pair a b) ≡ 2
pair-AB = refl

pair-AC : Solve.rank (pair a c) ≡ 2
pair-AC = refl

pair-BC : Solve.rank (pair b c) ≡ 2
pair-BC = refl

sum-ABC : Solve.rank triple ≡ 2
sum-ABC = refl
