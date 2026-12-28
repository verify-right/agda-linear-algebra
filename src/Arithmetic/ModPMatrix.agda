{-# OPTIONS --safe --without-K #-}
-- Reduction mod p of integer matrices commutes with sums, products and the identity.
--
-- For `modp : ℤ → Fin p` (`Arithmetic.ModPHom`): modp (Σ f) = Σ modp ∘ f (`modp-sum`), and entrywise reduction
-- `reduce-matrix` sends the product of `Matrix.Base` over ℤ to the product `_∙_` of `LinearAlgebra.ImageCount` over 𝔽_p
-- (`reduce-·`) and the identity to `Id` (`reduce-I`).
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module Arithmetic.ModPMatrix (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (suc; zero)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_)
import Data.Integer.Properties as ZP
open import Data.Integer.Base as Z using (ℤ; +_)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) as ZM
open import Matrix.IdentityBlocks (CommutativeRing.semiring ZP.+-*-commutativeRing) using (I-same; I-off)
open import Arithmetic.FinPrimeField k prime using (F; _⊕_; _⊗_; 𝟘; 𝟙; isCommutativeRing; inverse; nontrivial)
open import Arithmetic.ModPHom k prime using (modp; modp-+; modp-*)
open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (Matrix; dot)
open import LinearAlgebra.ImageCount isCommutativeRing inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isCommutativeRing inverse nontrivial using (Id)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid (record { isCommutativeRing = isCommutativeRing })) using (sum)
import Algebra.FinSum as FinSum

private
  module ZS = ZM

modp-sum : ∀ n (f : Fin n → ℤ) → modp (ZM.sum f) ≡ sum (λ i → modp (f i))
modp-sum _ = FinSum.hom (CommutativeRing.+-monoid (record { isCommutativeRing = isCommutativeRing })) modp modp-+ refl

-- Entrywise reduction.
reduce-matrix : ∀ {m n} → ZM.Matrix m n → Matrix m n
reduce-matrix A i j = modp (A i j)

reduce-· : ∀ {m k n} (A : ZM.Matrix m k) (B : ZM.Matrix k n) i j →
  modp ((A ZM.· B) i j) ≡ (reduce-matrix A ∙ reduce-matrix B) i j
reduce-· {k = l} A B i j = trans (modp-sum l (λ t → A i t Z.* B t j)) (sum-cong (λ t → modp-* (A i t) (B t j)))
  where
  open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid (record { isCommutativeRing = isCommutativeRing })) using (sum-cong-≗)
  sum-cong : ∀ {n} {f g : Fin n → F} → (∀ t → f t ≡ g t) → sum f ≡ sum g
  sum-cong = sum-cong-≗

reduce-I : ∀ {n} (i j : Fin n) → modp (ZM.I i j) ≡ Id n i j
reduce-I {n} i j with i ≟ j
... | yes refl = cong modp (I-same i)
... | no ne = cong modp (I-off i j ne)
