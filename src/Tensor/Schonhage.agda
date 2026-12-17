{-# OPTIONS --safe --without-K #-}
-- TauCeti.CoordTensor.hasBorderDecomposition_mmRect_add_mmRect,
-- positive outer dimensions. The dot coordinates are interior pairs.
open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
import Tensor.Coefficients
module Tensor.Schonhage {c ℓ} (R : CommutativeSemiring c ℓ) (P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws R (CommutativeRing.commutativeSemiring P)) (m n : ℕ) where

open CommutativeSemiring R hiding (zero)
private
  module S = CommutativeRing P
  Q = S.commutativeSemiring
open import Data.Fin.Base using (Fin; zero; suc; remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Tensor.Finite R
import Tensor.Finite Q as F
open import Tensor.Degeneration R Q L using (Approx; approx)
open Tensor.Coefficients.Laws L
open Tensor.Coefficients.Leading R Q L
open import Tensor.Simultaneous P X m n

-- At the scalar output only two matching interior coordinates survive.
scalar-entry : Input m → Input n → Carrier
scalar-entry (inj₂ (i , j)) (inj₂ (k , l)) = I i k * I l j
scalar-entry _ _ = 0#

row : Input m → Fin cells → Carrier
row (inj₁ i) q = I i (proj₁ (remQuot {suc m} (suc n) q))
row (inj₂ _) q = 0#

col : Input n → Fin cells → Carrier
col (inj₁ j) q = I j (proj₂ (remQuot {suc m} (suc n) q))
col (inj₂ _) q = 0#

target : Tensor shape
target (x , y , zero , tt) = scalar-entry (decode m x) (decode n y)
target (x , y , suc q , tt) = row (decode m x) q * col (decode n y) q

private
  delta : ∀ {d} (i j : Fin d) → coeff (F.I i j) 0 ≈ I i j
  delta zero zero = unit
  delta zero (suc j) = nil 0
  delta (suc i) zero = nil 0
  delta (suc i) (suc j) = delta i j

  scalar-ok : ∀ x y → Lead 2 (scalar x y) (scalar-entry x y)
  scalar-ok (inj₁ _) y = (λ i _ → nil i) , nil 2
  scalar-ok (inj₂ _) (inj₁ _) = (λ i _ → nil i) , nil 2
  scalar-ok (inj₂ (i , j)) (inj₂ (k , l)) = raise (raise
    ((λ i ()) , trans (start (F.I i k) (F.I l j)) (*-cong (delta i k) (delta l j))))

  row-ok : ∀ x q → coeff (a x q) 0 ≈ row x q
  row-ok (inj₁ i) q = trans (respect (S.*-identityʳ _) 0) (delta i (proj₁ (remQuot {suc m} (suc n) q)))
  row-ok (inj₂ _) q = shift₀ _

  col-ok : ∀ y q → coeff (b y q) 0 ≈ col y q
  col-ok (inj₁ j) q = trans (respect (S.*-identityˡ _) 0) (delta j (proj₂ (remQuot {suc m} (suc n) q)))
  col-ok (inj₂ _) q = shift₀ _

simultaneous : Approx target 2 (suc cells)
simultaneous = approx terms λ where
  (x , y , zero , tt) → change (scalar-law x y) refl (scalar-ok (decode m x) (decode n y))
  (x , y , suc q , tt) → change (outer-law x y q) refl (raise (raise
    ((λ i ()) , trans (start (a (decode m x) q) (b (decode n y) q))
      (*-cong (row-ok (decode m x) q) (col-ok (decode n y) q)))))
