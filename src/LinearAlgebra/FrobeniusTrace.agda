{-# OPTIONS --safe --without-K #-}
-- The trace Tr x = x + x^q + … + x^(q^(d−1)) from K to its fixed field,
-- as a polynomial of degree q^(d−1).
--
-- Φ(Tr x) + x = Tr x + Φᵈ x = Tr x + x, so Tr x is fixed by Φ. Tr is additive
-- and commutes with multiplication by fixed elements.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Definition 2.22 and Theorem 2.23 (properties of the trace).
open import Data.Nat.Base using (ℕ)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import LinearAlgebra.PrimeCharacteristic using (Characteristic)
module LinearAlgebra.FrobeniusTrace {q d Q : ℕ}
  (E : Extension q d Q) (C : Characteristic E) where

open import Data.Nat.Base using (zero; suc; _^_; _<_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open Extension E
open import LinearAlgebra.PrimeCharacteristic E using (K-ring)
open import LinearAlgebra.FrobeniusAdditive E C
open import LinearAlgebra.FrobeniusFixedField E using (2≤q; xpow; eval-xpow; coeff-xpow-self; coeff-xpow-above)
open CommutativeRing K-ring using (+-assoc; +-comm; +-group; distribˡ; +-commutativeMonoid)
open import Algebra.Properties.Group +-group using () renaming (∙-cancelʳ to +-cancelʳ)
open import Algebra.Structures using ()
import Algebra.Properties.CommutativeSemigroup as CS
open CS (record { isCommutativeSemigroup = record
  { isSemigroup = CommutativeRing.+-isSemigroup K-ring ; comm = +-comm } })
  using (medial)

-- Tr n x = Σ_{i<n} x^(q^i).
Tr : ℕ → Fin Q → Fin Q
Tr zero x = zeroK
Tr (suc n) x = Φⁿ n x +K Tr n x

Tr-add : ∀ n x y → Tr n (x +K y) ≡ Tr n x +K Tr n y
Tr-add zero x y = sym (CommutativeRing.+-identityˡ K-ring zeroK)
Tr-add (suc n) x y = trans (cong₂ _+K_ (Φⁿ-add n x y) (Tr-add n x y))
  (medial (Φⁿ n x) (Φⁿ n y) (Tr n x) (Tr n y))

-- Φ(Tr n x) + x = Tr n x + Φⁿ x.
Tr-step : ∀ n x → Φ (Tr n x) +K x ≡ Tr n x +K Φⁿ n x
Tr-step zero x = cong (_+K x) Φ-zero
Tr-step (suc n) x = trans (cong (_+K x) (Φ-add (Φⁿ n x) (Tr n x)))
  (trans (+-assoc (Φⁿ (suc n) x) (Φ (Tr n x)) x)
    (trans (cong (Φⁿ (suc n) x +K_) (Tr-step n x))
      (trans (+-comm (Φⁿ (suc n) x) (Tr n x +K Φⁿ n x))
        (cong (_+K Φⁿ (suc n) x) (+-comm (Tr n x) (Φⁿ n x))))))

Tr-fixed : ∀ x → Φ (Tr d x) ≡ Tr d x
Tr-fixed x = +-cancelʳ x _ _ (trans (Tr-step d x) (cong (Tr d x +K_) (Φᵈ x)))

Φⁿ-fixed : ∀ c → Φ c ≡ c → ∀ n → Φⁿ n c ≡ c
Φⁿ-fixed c fc zero = refl
Φⁿ-fixed c fc (suc n) = trans (cong Φ (Φⁿ-fixed c fc n)) fc

Tr-scale : ∀ c → Φ c ≡ c → ∀ n x → Tr n (c *K x) ≡ c *K Tr n x
Tr-scale c fc zero x = sym (CommutativeRing.zeroʳ K-ring c)
Tr-scale c fc (suc n) x = trans (cong₂ _+K_ (trans (Φⁿ-mul n c x) (cong (_*K Φⁿ n x) (Φⁿ-fixed c fc n))) (Tr-scale c fc n x))
  (sym (distribˡ c (Φⁿ n x) (Tr n x)))

------------------------------------------------------------------------
-- The trace polynomial Σ_{i<n} X^(q^i) has degree q^(n−1).

open import Algebra.Polynomial.Base field-K using (Poly; coeff; eval; _+ₚ_)
import Algebra.Polynomial.Base field-K as P
open import Algebra.Polynomial.Degree field-K _≟_ using (Degree; degree-at)
open import Algebra.Polynomial.RationalReconstruction field-K _≟_ inverse-K nontrivial-K using (Below; below; vanish; degree-+)
open import Data.List.Base using ([])
import Data.Nat.Properties as ℕP

Tpoly : ℕ → Poly
Tpoly zero = []
Tpoly (suc n) = xpow (q ^ n) +ₚ Tpoly n

eval-Tpoly : ∀ n x → eval (Tpoly n) x ≡ Tr n x
eval-Tpoly zero x = refl
eval-Tpoly (suc n) x = trans (P.eval-+ (xpow (q ^ n)) (Tpoly n) x)
  (cong₂ _+K_ (trans (eval-xpow (q ^ n) x) (trans (power-K≡^ (q ^ n) x) (sym (Φⁿ-power n x)))) (eval-Tpoly n x))

pow-< : ∀ n → q ^ n < q ^ suc n
pow-< n = ℕP.^-monoʳ-< q 2≤q (ℕP.n<1+n n)

xpow-degree : ∀ n → Degree (xpow n) n
xpow-degree n = degree-at (λ z → nontrivial-K (trans (sym (coeff-xpow-self n)) z)) (coeff-xpow-above n)

Tpoly-below : ∀ n → Below (Tpoly n) (q ^ n)
Tpoly-below zero = below λ _ _ → refl
Tpoly-below (suc n) = below λ i le → trans (P.coeff-+ (xpow (q ^ n)) (Tpoly n) i)
  (trans (cong₂ _+K_ (coeff-xpow-above (q ^ n) i (ℕP.<-≤-trans (pow-< n) le))
                     (vanish (Tpoly-below n) i (ℕP.≤-trans (ℕP.<⇒≤ (pow-< n)) le)))
    (CommutativeRing.+-identityˡ K-ring zeroK))

Tpoly-degree : ∀ n → Degree (Tpoly (suc n)) (q ^ n)
Tpoly-degree n = degree-+ (xpow-degree (q ^ n)) (Tpoly-below n)
