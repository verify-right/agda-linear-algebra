{-# OPTIONS --safe --without-K #-}
-- A difference between an interior coordinate and the boundary has
-- zero total and pairs with interior coordinate vectors as a delta.
open import Algebra.Bundles using (CommutativeRing)
module Tensor.Grid {c ℓ} (P : CommutativeRing c ℓ) where

open CommutativeRing P hiding (zero)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Matrix.Base semiring using (sum; I; delta-left; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Kronecker commutativeSemiring using (sum-combine; sum-product)
import Relation.Binary.PropositionalEquality as E

private variable m n : ℕ

dot : (Fin m → Carrier) → (Fin m → Carrier) → Carrier
dot a b = sum (λ i → a i * b i)

grid : (Fin m → Carrier) → (Fin n → Carrier) → Fin (m N.* n) → Carrier
grid {m} {n} a b i = a (proj₁ (remQuot {m} n i)) * b (proj₂ (remQuot {m} n i))

grid-dot : (a b : Fin m → Carrier) (u v : Fin n → Carrier) →
  dot (grid a u) (grid b v) ≈ dot a b * dot u v
grid-dot {m} {n} a b u v = trans (sum-combine m {n} (λ i → grid a u i * grid b v i))
  (trans (sum-cong-≋ λ i → sum-cong-≋ λ j →
    trans (reflexive (E.cong (λ p → (a (proj₁ p) * u (proj₂ p)) * (b (proj₁ p) * v (proj₂ p)))
      (remQuot-combine i j))) (medial _ _ _ _))
    (sym (sum-product (λ i → a i * b i) (λ j → u j * v j))))

scale : Carrier → (Fin m → Carrier) → Fin m → Carrier
scale x a i = x * a i

scale-dot : ∀ x y (a b : Fin m → Carrier) →
  dot (scale x a) (scale y b) ≈ (x * y) * dot a b
scale-dot x y a b = trans (sum-cong-≋ λ i → medial x (a i) y (b i))
  (sym (*-distribˡ-sum _ (λ i → a i * b i)))

pulse : Fin m → Fin (suc m) → Carrier
pulse i zero = - 1#
pulse i (suc j) = I i j

ones : Fin m → Carrier
ones _ = 1#

flip : (a b : Fin m → Carrier) → dot a b ≈ dot b a
flip a b = sum-cong-≋ λ i → *-comm (a i) (b i)

cancel : ∀ (i : Fin m) → dot (pulse i) ones ≈ 0#
cancel i = trans (+-cong (*-identityʳ _) (delta-left i ones)) (-‿inverseˡ _)

-- Output a single grid entry scaled by X².
select : ∀ X (a b : Fin m → Carrier) j →
  sum (λ i → a i * (b i * ((I j i * (X * X)) * 1#))) ≈ X * (X * (a j * b j))
select X a b j = trans (sum-cong-≋ (λ i → rearrange (a i) (b i) (I j i)))
  (delta-left j (λ i → X * (X * (a i * b i))))
  where
  rearrange : ∀ u v d → u * (v * ((d * (X * X)) * 1#)) ≈ d * (X * (X * (u * v)))
  rearrange u v d = trans (*-cong refl (*-cong refl (*-identityʳ _)))
    (trans (sym (*-assoc _ _ _)) (trans (*-comm _ _)
      (trans (*-assoc _ _ _) (*-cong refl (*-assoc _ _ _)))))
