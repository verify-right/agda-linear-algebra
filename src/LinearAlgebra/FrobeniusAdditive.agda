{-# OPTIONS --safe --without-K #-}
-- In characteristic p with q = p^k, x ↦ x^q is a ring endomorphism of K:
-- (x + y)^(p^k) = x^(p^k) + y^(p^k) by iterating the freshman's dream.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter V, §5;
--   `Algebra.Frobenius.Characteristic.frobenius-+` in agda-polynomial-algebra.
open import Data.Nat.Base using (ℕ)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import LinearAlgebra.PrimeCharacteristic using (Characteristic)
module LinearAlgebra.FrobeniusAdditive {q d Q : ℕ}
  (E : Extension q d Q) (C : Characteristic E) where

open import Data.Nat.Base using (zero; suc; _*_; _^_; _≤_; ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (foldr; replicate)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open Extension E
open Characteristic C
open import LinearAlgebra.PrimeCharacteristic E using (K-ring)
open CommutativeRing K-ring using (*-comm; *-identityʳ; zeroʳ; zeroˡ)
import Algebra.Frobenius K-ring as Frob
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring K-ring) using (^-assocʳ) renaming (_^_ to _^K_)
open import Algebra.Properties.CommutativeSemiring.Exp (CommutativeRing.commutativeSemiring K-ring) using (^-distrib-*)
open import LinearAlgebra.FrobeniusEmbedding E using (power-K)

-- The explicit power agrees with the library power.
power-K≡^ : ∀ n x → power-K n x ≡ x ^K n
power-K≡^ zero x = refl
power-K≡^ (suc n) x = cong (x *K_) (power-K≡^ n x)

private
  module Fr = Frob.Characteristic prime char

-- (x + y)^(p^n) = x^(p^n) + y^(p^n).
add-pⁿ : ∀ n x y → ((x +K y) ^K (p ^ n)) ≡ (x ^K (p ^ n)) +K (y ^K (p ^ n))
add-pⁿ zero x y = trans (*-identityʳ' (x +K y)) (cong₂ _+K_ (sym (*-identityʳ' x)) (sym (*-identityʳ' y)))
  where
  *-identityʳ' : ∀ z → z ^K 1 ≡ z
  *-identityʳ' z = CommutativeRing.*-identityʳ K-ring z
add-pⁿ (suc n) x y = trans (sym (^-assocʳ (x +K y) p (p ^ n)))
  (trans (cong (_^K (p ^ n)) (Fr.frobenius-+ x y))
    (trans (add-pⁿ n (x ^K p) (y ^K p))
      (cong₂ _+K_ (^-assocʳ x p (p ^ n)) (^-assocʳ y p (p ^ n)))))

------------------------------------------------------------------------
-- The q-power map Φ and its iterates.

open import LinearAlgebra.FrobeniusFixedField E using (2≤q)
import LinearAlgebra.FiniteFieldFrobenius as FF
private module FK = FF field-K inverse-K nontrivial-K

Φ : Fin Q → Fin Q
Φ x = power-K q x

Φ-add : ∀ x y → Φ (x +K y) ≡ Φ x +K Φ y
Φ-add x y = trans (power-K≡^ q (x +K y))
  (trans (go card-F) (sym (cong₂ _+K_ (power-K≡^ q x) (power-K≡^ q y))))
  where
  go : q ≡ p ^ k → ((x +K y) ^K q) ≡ (x ^K q) +K (y ^K q)
  go e = trans (cong ((x +K y) ^K_) e) (trans (add-pⁿ k x y) (cong₂ _+K_ (cong (x ^K_) (sym e)) (cong (y ^K_) (sym e))))

Φ-mul : ∀ x y → Φ (x *K y) ≡ Φ x *K Φ y
Φ-mul x y = trans (power-K≡^ q (x *K y))
  (trans (^-distrib-* x y q) (sym (cong₂ _*K_ (power-K≡^ q x) (power-K≡^ q y))))

Φ-zero : Φ zeroK ≡ zeroK
Φ-zero = go q 2≤q
  where
  go : ∀ n → 2 ≤ n → power-K n zeroK ≡ zeroK
  go (suc n) _ = zeroˡ (power-K n zeroK)

Φⁿ : ℕ → Fin Q → Fin Q
Φⁿ zero x = x
Φⁿ (suc n) x = Φ (Φⁿ n x)

Φⁿ-add : ∀ n x y → Φⁿ n (x +K y) ≡ Φⁿ n x +K Φⁿ n y
Φⁿ-add zero x y = refl
Φⁿ-add (suc n) x y = trans (cong Φ (Φⁿ-add n x y)) (Φ-add _ _)

Φⁿ-zero : ∀ n → Φⁿ n zeroK ≡ zeroK
Φⁿ-zero zero = refl
Φⁿ-zero (suc n) = trans (cong Φ (Φⁿ-zero n)) Φ-zero

Φⁿ-mul : ∀ n x y → Φⁿ n (x *K y) ≡ Φⁿ n x *K Φⁿ n y
Φⁿ-mul zero x y = refl
Φⁿ-mul (suc n) x y = trans (cong Φ (Φⁿ-mul n x y)) (Φ-mul _ _)

-- Φⁿ n x = x^(q^n).
Φⁿ-power : ∀ n x → Φⁿ n x ≡ x ^K (q ^ n)
Φⁿ-power zero x = sym (CommutativeRing.*-identityʳ K-ring x)
Φⁿ-power (suc n) x = trans (power-K≡^ q (Φⁿ n x))
  (trans (cong (_^K q) (Φⁿ-power n x))
    (trans (^-assocʳ x (q ^ n) q) (cong (x ^K_) (ℕ-comm (q ^ n) q))))
  where open import Data.Nat.Properties using () renaming (*-comm to ℕ-comm)

-- Φᵈ = id, since |K| = q^d and x^|K| = x.
Φᵈ : ∀ x → Φⁿ d x ≡ x
Φᵈ x = trans (Φⁿ-power d x) (trans (cong (x ^K_) (sym card-K))
  (trans (sym (power-K≡^ Q x)) (FK.frobenius x)))
