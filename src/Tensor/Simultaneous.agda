{-# OPTIONS --safe --without-K #-}
-- Schönhage's grid. The zero output is the scalar product. Other
-- outputs are the entries of the outer product in row-major order.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
module Tensor.Simultaneous {c ℓ} (P : CommutativeRing c ℓ)
  (X : CommutativeRing.Carrier P) (m n : ℕ) where

open CommutativeRing P hiding (zero)
import Data.Nat.Base as N
open import Data.Fin.Base using (Fin; zero; suc; splitAt; remQuot)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
open import Tensor.Finite commutativeSemiring
open import Tensor.Decomposition commutativeSemiring
open import Tensor.Grid P

cells = suc m N.* suc n
extra = m N.* n
shape : Shape
shape = (suc m N.+ extra) ∷ (suc n N.+ extra) ∷ suc cells ∷ []

Input : ℕ → Set
Input k = Fin (suc k) ⊎ (Fin m × Fin n)

decode : ∀ k → Fin (suc k N.+ extra) → Input k
decode k x with splitAt (suc k) x
... | inj₁ i = inj₁ i
... | inj₂ i = inj₂ (remQuot {m} n i)

a : Input m → Fin cells → Carrier
a (inj₁ i) = grid (I i) (ones {suc n})
a (inj₂ (i , j)) = scale X (grid (pulse i) (I (suc j)))

b : Input n → Fin cells → Carrier
b (inj₁ j) = grid (ones {suc m}) (I j)
b (inj₂ (i , j)) = scale X (grid (I (suc i)) (pulse j))

flag : ∀ {k} → Input k → Carrier
flag (inj₁ _) = 1#
flag (inj₂ _) = 0#

out : Fin cells → Fin (suc cells) → Carrier
out p zero = 1#
out p (suc q) = I q p * (X * X)

terms : Fin (suc cells) → Pure shape
terms zero = (λ x → flag (decode m x)) ∷ (λ y → flag (decode n y)) ∷
  (λ { zero → - 1# ; (suc _) → 0# }) ∷ []
terms (suc p) = (λ x → a (decode m x) p) ∷ (λ y → b (decode n y) p) ∷ out p ∷ []

scalar : Input m → Input n → Carrier
scalar (inj₂ (i , j)) (inj₂ (k , l)) = X * (X * (I i k * I l j))
scalar _ _ = 0#

private
  scaled : (f g : Fin cells → Carrier) → dot f g ≈ 0# → dot (scale X f) g ≈ 0#
  scaled f g e = trans (sum-cong-≋ λ i → *-assoc X (f i) (g i))
    (trans (sym (*-distribˡ-sum X (λ i → f i * g i))) (trans (*-cong refl e) (zeroʳ X)))

  core : ∀ (x : Input m) (y : Input n) → flag x * (flag y * (- 1# * 1#)) + dot (a x) (b y) ≈ scalar x y
  core (inj₁ i) (inj₁ j) = trans (+-cong
    (trans (*-identityˡ _) (trans (*-identityˡ _) (*-identityʳ _)))
    (trans (grid-dot (I i) ones ones (I j))
      (trans (*-cong (delta-left i ones) (trans (flip ones (I j)) (delta-left j ones)))
        (*-identityˡ _)))) (-‿inverseˡ _)
  core (inj₁ i) (inj₂ (k , l)) = trans (+-cong
    (trans (*-identityˡ _) (zeroˡ _))
    (trans (flip (a (inj₁ i)) (b (inj₂ (k , l))))
      (scaled (grid (I (suc k)) (pulse l)) (a (inj₁ i))
        (trans (grid-dot (I (suc k)) (I i) (pulse l) ones)
          (trans (*-cong refl (cancel l)) (zeroʳ _)))))) (+-identityˡ _)
  core (inj₂ (i , j)) (inj₁ l) = trans (+-cong (zeroˡ _)
    (scaled (grid (pulse i) (I (suc j))) (b (inj₁ l))
      (trans (grid-dot (pulse i) ones (I (suc j)) (I l))
        (trans (*-cong (cancel i) refl) (zeroˡ _))))) (+-identityˡ _)
  core (inj₂ (i , j)) (inj₂ (k , l)) = trans (+-cong (zeroˡ _)
    (trans (scale-dot X X (grid (pulse i) (I (suc j))) (grid (I (suc k)) (pulse l)))
      (trans (*-cong refl (trans (grid-dot (pulse i) (I (suc k)) (I (suc j)) (pulse l))
        (*-cong (trans (flip (pulse i) (I (suc k))) (delta-left (suc k) (pulse i)))
          (delta-left (suc j) (pulse l))))) (*-assoc _ _ _)))) (+-identityˡ _)

scalar-law : ∀ x y → eval terms (x , y , zero , tt) ≈ scalar (decode m x) (decode n y)
scalar-law x y = trans (+-cong refl (sum-cong-≋ {cells} λ p → clean (a (decode m x) p) (b (decode n y) p)))
  (core (decode m x) (decode n y))
  where
  clean : ∀ u v → u * (v * (1# * 1#)) ≈ u * v
  clean u v = *-cong refl (trans (*-cong refl (*-identityʳ 1#)) (*-identityʳ v))

outer-law : ∀ x y q → eval terms (x , y , suc q , tt) ≈
  X * (X * (a (decode m x) q * b (decode n y) q))
outer-law x y q = trans (+-cong (trans (*-cong refl (trans (*-cong refl (zeroˡ _)) (zeroʳ _))) (zeroʳ _))
  (select X (a (decode m x)) (b (decode n y)) q)) (+-identityˡ _)
