{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module LocalOrder {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as Nat using (ℕ; zero; suc; _<_)
open import Data.Product.Base using (_,_; proj₁)
open import Polynomial.ListRing R using (Poly; polyRing; coeff; const; _*ₚ_)
open import Polynomial.ListTaylor R using (pow; taylor; plus; compose-*; compose-const)
open import TensorClient R using (laws)
open import Tensor.Coefficients commutativeSemiring
  (CommutativeRing.commutativeSemiring polyRing) using (module Leading)
open Leading laws using (Lead; times; change)

scalar : Carrier → ℕ → Carrier
scalar u zero = 1#
scalar u (suc r) = u * scalar u r

-- A lower bound h suffices. The coefficient need not be regular.
power-jet : ∀ a f h u → Lead h (taylor a f) u → ∀ r →
  Lead (r Nat.* h) (taylor a (pow f r)) (scalar u r)
power-jet a f h u z zero = change (compose-const 1# (plus a)) refl ((λ i ()) , refl)
power-jet a f h u z (suc r) = change (compose-* f (pow f r) (plus a)) refl
  (times {h} {r Nat.* h} {taylor a f} {taylor a (pow f r)} z (power-jet a f h u z r))

root-order : ∀ a f → coeff (taylor a f) 0 ≈ 0# → ∀ r i → i < r →
  coeff (taylor a (pow f r)) i ≈ 0#
root-order a f e r i lt = proj₁ (power-jet a f 1 (coeff (taylor a f) 1)
  (z , refl) r) i (E.subst (i <_) (E.sym (NP.*-identityʳ r)) lt)
  where
  import Data.Nat.Properties as NP
  import Relation.Binary.PropositionalEquality as E
  z : ∀ j → j < 1 → coeff (taylor a f) j ≈ 0#
  z zero _ = e
  z (suc j) (Nat.s≤s ())

open import Polynomial.UnitNodeVanishing R using (root-jet)
open import Polynomial.ListRing R using (eval)

vanish : ∀ a f → eval f a ≈ 0# → ∀ r i → i < r →
  coeff (taylor a (pow f r)) i ≈ 0#
vanish a f e = root-order a f (root-jet a f e 0 (Nat.s≤s Nat.z≤n))
