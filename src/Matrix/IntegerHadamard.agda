{-# OPTIONS --safe --without-K #-}
-- Integer Hadamard proof from agda-math Matrix.VanishingCertificate at 17319ac813872aa55cfcc67f61f82c4ffe893002.
module Matrix.IntegerHadamard where

open import Data.Integer.Base as ℤ using (_≤_)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate)
open import Data.Vec.Properties using (tabulate-∘)
import Data.Rational.Base as ℚ
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Arithmetic.IntegerRational
open import Algebra.Bundles using (CommutativeRing)
import Algebra.RationalOrder as QO
import Matrix.Hadamard ℤP.+-*-commutativeRing ordered square-nonneg as HZ
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det; Row)
import Matrix.Determinant QP.+-*-commutativeRing as DQ
open import Matrix.Determinant.Hom ℤP.+-*-commutativeRing QP.+-*-commutativeRing ι isRingHomomorphism
  using (det-hom; sum-hom)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Decidable.Core using (yes; no)

private
  zero-or-unit : ∀ p → p ≡ ℚ.0ℚ ⊎ Σ ℚ.ℚ (λ q → p ℚ.* q ≡ ℚ.1ℚ)
  zero-or-unit p with p QP.≟ ℚ.0ℚ
  ... | yes e = inj₁ e
  ... | no ne = inj₂ (ℚ.1/_ p {{ℚ.≢-nonZero ne}} , QP.*-inverseʳ p {{ℚ.≢-nonZero ne}})

import Matrix.HadamardField
private module HQ = Matrix.HadamardField QP.+-*-commutativeRing QO.ordered QO.square-nonneg QP.≤-antisym zero-or-unit
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing)
  using (sum-cong-≋)

------------------------------------------------------------------------
-- Integer Hadamard

private
  norms-hom : ∀ {k d} (rs : Vec (Row k) d) → ι (HZ.norms rs) ≡ HQ.norms (map (λ r j → ι (r j)) rs)
  norms-hom [] = refl
  norms-hom {k} (r ∷ rs) = trans (*-homo (HZ.dot r r) (HZ.norms rs))
    (cong₂ ℚ._*_ (trans (sum-hom (λ l → r l ℤ.* r l)) (sum-cong-≋ {k} (λ l → *-homo (r l) (r l)))) (norms-hom rs))

hadamard-ℤ : ∀ {n} (A : Fin n → Row n) → det A ℤ.* det A ≤ HZ.norms (tabulate A)
hadamard-ℤ A = reflect-≤ (subst₂ ℚ._≤_ (sym lhs) (sym rhs) (HQ.hadamard HQ.projection B))
  where
  B = λ i j → ι (A i j)
  lhs : ι (det A ℤ.* det A) ≡ DQ.det B ℚ.* DQ.det B
  lhs = trans (*-homo (det A) (det A)) (cong₂ ℚ._*_ (det-hom A) (det-hom A))
  rhs : ι (HZ.norms (tabulate A)) ≡ HQ.norms (tabulate B)
  rhs = trans (norms-hom (tabulate A)) (cong HQ.norms (sym (tabulate-∘ (λ r j → ι (r j)) A)))
