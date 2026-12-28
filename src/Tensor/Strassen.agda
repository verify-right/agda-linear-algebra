{-# OPTIONS --safe --without-K #-}

-- Strassen's algorithm as a tensor decomposition, over any commutative ring.
--
--   `strassen`         ⟨2,2,2⟩ is a sum of 7 pure tensors
--   `strassen-power`   ⟨2ᵏ,2ᵏ,2ᵏ⟩ is a sum of 7ᵏ pure tensors; with `mm-algorithm`
--                      two 2ᵏ×2ᵏ matrices are multiplied with 7ᵏ products
-- The 64 equations between coefficients are decided over ℤ and mapped to the
-- ring by the homomorphism ℤ → R.
-- Reference: V. Strassen, Gaussian elimination is not optimal, Numer. Math. 13
-- (1969), https://doi.org/10.1007/BF02165411
open import Algebra.Bundles using (CommutativeRing)

module Tensor.Strassen {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (_≈_; refl; trans; reflexive; *-cong; commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; remQuot)
open import Data.Fin.Properties using (all?)
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; 1ℤ; -1ℤ)
open import Data.Integer.Properties using (_≟_; +-*-commutativeSemiring)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Polynomial.IntegerSolver R using (int; int-+; int-*)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Nullary.Decidable using (from-yes)
open import Tensor.Decomposition commutativeSemiring using (Exact)
open import Tensor.Finite commutativeSemiring using (I)
open import Tensor.MatrixMultiplication commutativeSemiring
open import Tensor.Rank commutativeSemiring using (exact-map; exact-restricts)
open import Tensor.Restriction commutativeSemiring using (restricts-congʳ; restricts-refl)

private
  module Z where
    open import Tensor.Decomposition +-*-commutativeSemiring public
    open import Tensor.Finite +-*-commutativeSemiring public using (I)
    open import Tensor.MatrixMultiplication +-*-commutativeSemiring public using (mm; cell)

  -- Coefficients of the entries 11, 12, 21, 22.
  left right output : Vec (Vec ℤ 4) 7
  left =
    (1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ []) ∷
    (0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ 1ℤ  ∷ []) ∷
    (1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ []) ∷
    (0ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ []) ∷
    (1ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ []) ∷
    (-1ℤ ∷ 0ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ []) ∷
    (0ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ -1ℤ ∷ []) ∷ []
  right =
    (1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ []) ∷
    (1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ []) ∷
    (0ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ -1ℤ ∷ []) ∷
    (-1ℤ ∷ 0ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ []) ∷
    (0ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ []) ∷
    (1ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ []) ∷
    (0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ 1ℤ  ∷ []) ∷ []
  output =
    (1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ []) ∷
    (0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ -1ℤ ∷ []) ∷
    (0ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ []) ∷
    (1ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ 0ℤ  ∷ []) ∷
    (-1ℤ ∷ 1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ []) ∷
    (0ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 1ℤ  ∷ []) ∷
    (1ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ 0ℤ  ∷ []) ∷ []

  terms : Fin 7 → Z.Pure (4 ∷ 4 ∷ 4 ∷ [])
  terms ρ = lookup (lookup left ρ) Z.∷ (lookup (lookup right ρ) Z.∷ (lookup (lookup output ρ) Z.∷ Z.[]))

  coefficients : ∀ x y z → Z.eval terms (x , y , z , tt) ≡ Z.mm 2 2 2 (x , y , z , tt)
  coefficients = from-yes (all? λ x → all? λ y → all? λ z → Z.eval terms (x , y , z , tt) ≟ Z.mm 2 2 2 (x , y , z , tt))

  integral : Z.Exact (Z.mm 2 2 2) 7
  integral = Z.exact terms λ (x , y , z , _) → coefficients x y z

  int-I : ∀ {n} (i j : Fin n) → int (Z.I i j) ≈ I i j
  int-I zero    zero    = refl
  int-I zero    (suc j) = refl
  int-I (suc i) zero    = refl
  int-I (suc i) (suc j) = int-I i j

  int-cell : ∀ {n m p} (u : Fin n × Fin m) (v : Fin m × Fin p) (w : Fin n × Fin p) → int (Z.cell u v w) ≈ cell u v w
  int-cell (i , j) (j′ , k) (i′ , k′) = trans (int-* (Z.I j j′) (Z.I i i′ ℤ.* Z.I k k′))
    (*-cong (int-I j j′) (trans (int-* (Z.I i i′) (Z.I k k′)) (*-cong (int-I i i′) (int-I k k′))))

strassen : Exact (mm 2 2 2) 7
strassen = exact-restricts (restricts-congʳ entries (restricts-refl _))
  (exact-map +-*-commutativeSemiring int (λ e → reflexive (≡.cong int e)) refl refl int-+ int-* integral)
  where
  entries : ∀ i → int (Z.mm 2 2 2 i) ≈ mm 2 2 2 i
  entries (x , y , z , tt) = int-cell (remQuot {2} 2 x) (remQuot {2} 2 y) (remQuot {2} 2 z)

strassen-power : ∀ k → Exact (mm (2 ^ k) (2 ^ k) (2 ^ k)) (7 ^ k)
strassen-power k = mm-power {2} k strassen
