{-# OPTIONS --safe --without-K #-}
-- In a finite extension K of F with |F| = q, the elements fixed by x ↦ x^q
-- are exactly the embedded elements of F.
--
-- The roots of X^q − X in K are the fixed points. The polynomial has degree q
-- and the q elements of F are roots, so a further root would give q + 1
-- distinct roots (`FiniteImageBound`).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 2.14 (the roots of X^q − X form the subfield with q elements).
open import Data.Nat.Base using (ℕ)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
module LinearAlgebra.FrobeniusFixedField {q d Q : ℕ}
  (E : Extension q d Q) where

open import Data.Nat.Base using (zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Fin.Base as Fin
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; _++_; _∷_; []; replicate)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open Extension E
open import LinearAlgebra.FrobeniusEmbedding E using (power-K; embedded-fixed)
import LinearAlgebra.FieldIntegral field-K inverse-K as Integral
import Algebra.Polynomial.Base field-K as P
import Algebra.Polynomial.Roots field-K _≟_ as R
open P using (Poly; coeff; eval; _+ₚ_; -ₚ_; X)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing P.Ring using (+-identityˡ; +-identityʳ; -‿inverseʳ; zeroʳ; *-identityʳ)

-- q ≥ 2: a field has two distinct elements.
two-elements : ∀ {n} (a b : Fin n) → a ≢ b → 2 ≤ n
two-elements {suc zero} Fin.zero Fin.zero ne = ⊥-elim (ne refl)
two-elements {suc (suc n)} _ _ _ = s≤s (s≤s z≤n)

2≤q : 2 ≤ q
2≤q = two-elements oneF zeroF nontrivial-F

-- X^n.
xpow : ℕ → Poly
xpow n = replicate n zeroK ++ oneK ∷ []

coeff-xpow-self : ∀ n → coeff (xpow n) n ≡ oneK
coeff-xpow-self zero = refl
coeff-xpow-self (suc n) = coeff-xpow-self n

coeff-xpow-above : ∀ n m → n < m → coeff (xpow n) m ≡ zeroK
coeff-xpow-above zero (suc m) _ = refl
coeff-xpow-above (suc n) (suc m) (s≤s lt) = coeff-xpow-above n m lt

coeff-xpow-below : ∀ n m → m < n → coeff (xpow n) m ≡ zeroK
coeff-xpow-below (suc n) zero _ = refl
coeff-xpow-below (suc n) (suc m) (s≤s lt) = coeff-xpow-below n m lt

eval-xpow : ∀ n x → eval (xpow n) x ≡ power-K n x
eval-xpow zero x = trans (cong (oneK +K_) (zeroʳ x)) (+-identityʳ oneK)
eval-xpow (suc n) x = trans (+-identityˡ _) (cong (x *K_) (eval-xpow n x))

eval-X : ∀ x → eval X x ≡ x
eval-X x = trans (+-identityˡ _) (trans (cong (x *K_) (trans (cong (oneK +K_) (zeroʳ x)) (+-identityʳ oneK))) (*-identityʳ x))

coeff-X-high : ∀ m → 2 ≤ m → coeff X m ≡ zeroK
coeff-X-high (suc (suc m)) _ = refl
coeff-X-high (suc zero) (s≤s ())
coeff-X-high zero ()

-- X^q − X.
frob-poly : Poly
frob-poly = xpow q +ₚ (-ₚ X)

eval-frob-poly : ∀ x → eval frob-poly x ≡ power-K q x +K (-K x)
eval-frob-poly x = trans (P.eval-+ (xpow q) (-ₚ X) x)
  (cong₂ _+K_ (eval-xpow q x) (trans (P.eval-neg X x) (cong -K_ (eval-X x))))

open import Algebra.Polynomial.Degree field-K _≟_ using (Degree; degree-at)

-- coefficients of −X above degree 1 vanish; −0 = 0.
neg-zero : -K zeroK ≡ zeroK
neg-zero = trans (sym (+-identityˡ _)) (-‿inverseʳ zeroK)

coeff-frob-poly : ∀ m → 2 ≤ m → coeff frob-poly m ≡ coeff (xpow q) m
coeff-frob-poly m le = trans (P.coeff-+ (xpow q) (-ₚ X) m)
  (trans (cong (coeff (xpow q) m +K_) (trans (P.coeff-neg X m) (trans (cong -K_ (coeff-X-high m le)) neg-zero)))
    (+-identityʳ _))

frob-degree : Degree frob-poly q
frob-degree = degree-at
  (λ z → nontrivial-K (trans (sym (coeff-xpow-self q)) (trans (sym (coeff-frob-poly q 2≤q)) z)))
  (λ m lt → trans (coeff-frob-poly m (≤-trans 2≤q (<⇒≤ lt))) (coeff-xpow-above q m lt))
  where open import Data.Nat.Properties using (≤-trans; <⇒≤)

Fixed : Fin Q → Set
Fixed x = power-K q x ≡ x

fixed-root : ∀ x → Fixed x → eval frob-poly x ≡ zeroK
fixed-root x fx = trans (eval-frob-poly x) (trans (cong (_+K -K x) fx) (-‿inverseʳ x))

private
  module D = R.Domain nontrivial-K Integral.integral

open import Data.List.Base using (length)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)

-- A nonzero polynomial of degree n over K has at most n distinct roots.
roots-bound : ∀ {f n} (xs : List (Fin Q)) → Degree f n → AllPairs _≢_ xs
  → All (λ a → eval f a ≡ zeroK) xs → length xs ≤ n
roots-bound = D.roots-bound

-- A list of distinct fixed points has at most q elements.
fixed-bound : ∀ (xs : List (Fin Q)) → AllPairs _≢_ xs → All Fixed xs → length xs ≤ q
fixed-bound xs distinct fixed = roots-bound xs frob-degree distinct
  (All.map (λ {x} fx → fixed-root x fx) fixed)

import LinearAlgebra.FiniteImageBound _≟_ embed embed-injective Fixed embedded-fixed fixed-bound as Image

-- Every fixed point is an embedded element of F; hence Fix(x ↦ x^q) ≃ F.
fixed-preimage : ∀ x → Fixed x → Σ (Fin q) λ a → embed a ≡ x
fixed-preimage = Image.image-preimage

fixed-equivalence : Image.FixedImageEquivalence
fixed-equivalence = Image.fixed-image-equivalence
