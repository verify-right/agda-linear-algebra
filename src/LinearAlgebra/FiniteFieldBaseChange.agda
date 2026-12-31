{-# OPTIONS --safe --without-K #-}
-- Base change from F_q to the field K = F_q[X]/(g) with qⁿ elements, applied to polynomials.
--
-- Let F be a field on Fin q and g ∈ F[X] irreducible of degree n = suc e. The embedding
-- `embed : F → K` of `LinearAlgebra.FiniteFieldTower` is a ring homomorphism, so
-- `Polynomial.Map` maps F[X] into K[X] coefficientwise. This module proves for that map:
--   * `embed-hom`: `embed` is a ring homomorphism (`embed-neg` is the only new fact);
--   * `eval-map`: evaluation commutes with the map, eval (mapP p) (embed x) = embed (eval p x);
--   * `map-divides`: a divisor in F[X] stays a divisor in K[X];
--   * `map-degree`: a polynomial of degree d keeps degree d (the leading coefficient stays
--     nonzero because `embed` is injective);
--   * `eval-pow`: eval (mapP (X^k)) a = a^k for every a ∈ K, where a^k is `pow k a`;
--   * `map-neg`, `eval-negX`: mapP (−p) ≈ −(mapP p), and eval (mapP (−X)) a = −a;
--   * `eval-G`: for G = X^(qⁿ) + (−X), eval (mapP G) a = 0 for every a ∈ K, by the Frobenius
--     identity a^(qⁿ) = a (`frobenius-qⁿ`).
-- Polynomial.Map and the list polynomial laws are from agda-polynomial-algebra; no new
-- polynomial representation is introduced.
-- References: Lidl and Niederreiter, Finite Fields, 2nd ed., Theorem 1.86 and Theorem 2.14;
-- Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §2 (extension of a homomorphism to polynomial rings).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import LinearAlgebra.FiniteFieldTower as FFT
import Polynomial.Map

module LinearAlgebra.FiniteFieldBaseChange {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin q)) (e : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g e)
  where

open FFT isFieldF inverseF 1≢0F using (module Tower)
open Tower g e J

import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.Base isField as PK
import Algebra.Polynomial.Congruence isFieldF as CF
import Algebra.Polynomial.Degree isFieldF _≟_ as DF
import Algebra.Polynomial.Degree isField _≟_ as DK

private
  RF : CommutativeRing _ _
  RF = record { isCommutativeRing = isFieldF }

  SK : CommutativeRing _ _
  SK = record { isCommutativeRing = isField }

  module FR = IsCommutativeRing isFieldF
  module KR = IsCommutativeRing isField
  module SKR = CommutativeRing SK

------------------------------------------------------------------------
-- The embedding is a ring homomorphism.

-- Additive inverses in K are unique: x + y = 0 and x + z = 0 give y = z.
neg-unique : ∀ {x y z} → x +K y ≡ 0K → x +K z ≡ 0K → y ≡ z
neg-unique {x} {y} {z} h1 h2 = trans (sym (KR.+-identityʳ y))
  (trans (cong (y +K_) (sym h2))
  (trans (sym (KR.+-assoc y x z))
  (trans (cong (_+K z) (trans (KR.+-comm y x) h1))
         (KR.+-identityˡ z))))

embed-neg : ∀ a → embed (⊖ a) ≡ -K embed a
embed-neg a = neg-unique
  (trans (sym (embed-add a (⊖ a))) (trans (cong embed (FR.-‿inverseʳ a)) embed-zero))
  (KR.-‿inverseʳ (embed a))

embed-hom : IsRingHomomorphism (CommutativeRing.rawRing RF) (CommutativeRing.rawRing SK) embed
embed-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = cong embed } ; homo = embed-add }
        ; ε-homo = embed-zero }
      ; *-homo = embed-mul }
    ; 1#-homo = embed-one }
  ; -‿homo = embed-neg }

------------------------------------------------------------------------
-- Coefficientwise image of polynomials.

private
  module M = Polynomial.Map RF SK embed embed-hom

open M public using (mapP)
open M using (map-coeff; map-cong; map-+; map-·; map-*; map-const)

-- Evaluation commutes with the map: a root-free computation on representatives.
eval-map : ∀ p x → PK.eval (mapP p) (embed x) ≡ embed (PF.eval p x)
eval-map [] x = sym embed-zero
eval-map (a ∷ p) x = trans
  (cong (embed a +K_) (trans (cong (embed x *K_) (eval-map p x)) (sym (embed-mul x (PF.eval p x)))))
  (sym (embed-add a (x ⊗ PF.eval p x)))

-- Divisibility is preserved: d ∣ p gives mapP d ∣ mapP p.
map-divides : ∀ {d p} → d PF.∣ p → mapP d PK.∣ mapP p
map-divides {d} {p} (PF.divides c e′) = PK.divides (mapP c) (PK.≈-trans (map-cong e′) (map-* c d))

-- Degrees are preserved: the leading coefficient stays nonzero since `embed` is injective.
map-degree : ∀ {p d} → DF.Degree p d → DK.Degree (mapP p) d
map-degree {p} {d} D = DK.degree-at lead above
  where
  lead : PK.coeff (mapP p) d ≢ 0K
  lead c≡0 = DF.Degree.leading D (embed-injective (trans (trans (sym (map-coeff p d)) c≡0) (sym embed-zero)))
  above : ∀ n → d < n → PK.coeff (mapP p) n ≡ 0K
  above n d<n = trans (map-coeff p n) (trans (cong embed (DF.Degree.above D n d<n)) embed-zero)

------------------------------------------------------------------------
-- Evaluation of X^k and of G = X^(qⁿ) + (−1)·X.

private
  X-K : PK.Poly
  X-K = 0K ∷ 1K ∷ []

  -- The image of X is 0 + 1·X in K[X].
  mapX-cong : mapP PF.X PK.≈ₚ X-K
  mapX-cong = PK.cons-cong embed-zero (PK.cons-cong refl PK.≈-refl)

  -- (−1)·a = −a in K.
  neg-one-mul : ∀ a → (-K 1K) *K a ≡ -K a
  neg-one-mul a = neg-unique h1 (KR.-‿inverseʳ a)
    where
    h1 : a +K ((-K 1K) *K a) ≡ 0K
    h1 = trans (cong (_+K ((-K 1K) *K a)) (sym (KR.*-identityˡ a)))
           (trans (sym (KR.distribʳ a 1K (-K 1K)))
           (trans (cong (_*K a) (KR.-‿inverseʳ 1K))
                  (SKR.zeroˡ a)))

  eval-X : ∀ a → PK.eval (mapP PF.X) a ≡ a
  eval-X a = trans (PK.eval-cong a mapX-cong)
    (trans (cong (0K +K_) (trans (cong (a *K_) (trans (cong (1K +K_) (SKR.zeroʳ a)) (KR.+-identityʳ 1K))) (KR.*-identityʳ a)))
           (KR.+-identityˡ a))

-- (a^k) for the polynomial X^k of F[X].
eval-pow : ∀ k a → PK.eval (mapP (CF.power PF.X k)) a ≡ pow k a
eval-pow zero a = trans (PK.eval-cong a (map-const 𝟙)) (PK.eval-const (embed 𝟙) a)
eval-pow (suc k) a = trans (PK.eval-cong a (map-* PF.X (CF.power PF.X k)))
  (trans (PK.eval-* (mapP PF.X) (mapP (CF.power PF.X k)) a)
         (cong₂ _*K_ (eval-X a) (eval-pow k a)))

-- The image of a negation: mapP (−p) ≈ −(mapP p), since `embed` preserves negation.
map-neg : ∀ p → mapP (PF.-ₚ_ p) PK.≈ₚ PK.-ₚ_ (mapP p)
map-neg [] = PK.≈-refl
map-neg (a ∷ p) = PK.cons-cong (embed-neg a) (map-neg p)

-- eval (mapP (−X)) a = −a. Uses only congruences, no ring computation in K.
eval-negX : ∀ a → PK.eval (mapP (PF.-ₚ_ PF.X)) a ≡ -K a
eval-negX a = trans (PK.eval-cong a (map-neg PF.X))
  (trans (PK.eval-neg (mapP PF.X) a) (cong (-K_) (eval-X a)))

-- G = X^(qⁿ) + (−X) over F_q. Its image vanishes on all of K: a^(qⁿ) − a = 0.
G : PF.Poly
G = CF.power PF.X (q ^ n) PF.+ₚ (PF.-ₚ_ PF.X)

eval-G : ∀ a → PK.eval (mapP G) a ≡ 0K
eval-G a = trans (PK.eval-cong a (map-+ (CF.power PF.X (q ^ n)) (PF.-ₚ_ PF.X)))
  (trans (PK.eval-+ (mapP (CF.power PF.X (q ^ n))) (mapP (PF.-ₚ_ PF.X)) a)
         (trans (cong₂ _+K_ (trans (eval-pow (q ^ n) a) (frobenius-qⁿ a)) (eval-negX a))
                (KR.-‿inverseʳ a)))
