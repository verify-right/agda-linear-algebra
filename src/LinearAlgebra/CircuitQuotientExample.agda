{-# OPTIONS --safe --without-K #-}
-- Paper 25, Proposition 3.3 (as reported in ATG review N13): over 𝔽₁₆, the family S of the 15 nonzero
-- binary vectors of 𝔽₂⁴ and x = (1, α, α², α³) (α⁴ = α + 1) has rank 4, so its relation space has
-- dimension 12.  The relations among the 15 binary vectors alone have dimension 11 = 15 - 4;
-- in the paper they are spanned by the triples u, v, u+v, and no circuit of rank ≤ 3 involves x, so the
-- quotient by W_{≤3} has dimension 16 - 11 = 5 > 4.  Computed here by `Elimination.Solve`:
-- the two dimensions.  Not formalized: that W_{≤3} equals the binary relations (needs the exclusion
-- of x from all 455 supports {x,a,b,c} and rank 11 of the triple matrix).
module LinearAlgebra.CircuitQuotientExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.DivMod using (_/_; _%_; _mod_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.F16
open import LinearAlgebra.Elimination isField₁₆ _≟_ inverse₁₆ using (Matrix; module Solve)

-- entry of the binary vector number j+1 (1 ≤ j+1 ≤ 15) at coordinate r
bitat : Fin 4 → ℕ → K
bitat zero n = (n % 2) mod 16
bitat (suc zero) n = ((n / 2) % 2) mod 16
bitat (suc (suc zero)) n = ((n / 4) % 2) mod 16
bitat (suc (suc (suc zero))) n = ((n / 8) % 2) mod 16

-- x = (1, α, α², α³) as field elements 1, 2, 4, 8
xcoord : Fin 4 → K
xcoord zero = k1
xcoord (suc zero) = α
xcoord (suc (suc zero)) = 4 mod 16
xcoord (suc (suc (suc zero))) = 8 mod 16

-- the 15 binary vectors as columns
B : Matrix 4 15
B r c = bitat r (toℕ c ℕ.+ 1)

-- the family S: 15 binary vectors and x
S : Matrix 4 16
S r zero = xcoord r
S r (suc c) = B r c

-- rank S = 4 (relations: 16 - 4 = 12)
nullity-S : Solve.nullity S ≡ 12
nullity-S = refl

-- relations among the binary vectors alone: 15 - 4 = 11
nullity-B : Solve.nullity B ≡ 11
nullity-B = refl
