{-# OPTIONS --safe --without-K #-}
-- A polynomial fibre sum with a computation rule. Keep the sum folded
-- while substituting a tower field and its elements into an equality.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
import Algebra.Properties.Monoid.Sum ℤP.+-0-monoid as MS
import LinearAlgebra.UniqueListCount as LC

module LinearAlgebra.QuadraticFibreSum
  {n : ℕ} {_+K_ _*K_ : Fin n → Fin n → Fin n} {⊖K : Fin n → Fin n} {0K 1K : Fin n}
  (isK : IsCommutativeRing _≡_ _+K_ _*K_ ⊖K 0K 1K)
  (invK : ∀ x → x ≢ 0K → ∃ λ y → x *K y ≡ 1K)
  (nonK : 1K ≢ 0K) where

open import Algebra.Polynomial.Base isK using (Poly; eval)
import LinearAlgebra.FiniteFieldUnitsFin isK invK nonK as UK

opaque
  S : Poly → ℤ
  S p = MS.sum {n} (λ x → ℤ.+ LC.count (λ y → (y *K y) ≟ eval p x) (0K ∷ UK.units))

  computation : ∀ p → S p ≡ MS.sum {n} (λ x → ℤ.+ LC.count (λ y → (y *K y) ≟ eval p x) (0K ∷ UK.units))
  computation p = refl

  S-cong : ∀ p q → (∀ x → eval p x ≡ eval q x) → S p ≡ S q
  S-cong p q e = MS.sum-cong-≗ (λ x → cong (λ z → ℤ.+ LC.count (λ y → (y *K y) ≟ z) (0K ∷ UK.units)) (e x))
