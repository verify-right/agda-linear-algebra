{-# OPTIONS --safe --without-K #-}
-- The fixed set of a power of Frobenius in F_{qⁿ} is a subfield.
--
-- Let φ = x ↦ x^q on K = F_{qⁿ} (`LinearAlgebra.FiniteFieldTower.Tower`),
-- with F_q of characteristic p. Since φ is a ring endomorphism
-- (`LinearAlgebra.FiniteFieldTowerExtension`), so is φ^r = x ↦ x^(q^r)
-- (`frob^-pow`), and its fixed set `Subfield r` contains 0, 1 and F_q and
-- is closed under +, −, · and inverses. This holds for every r; when r ∣ n
-- the subfield has q^r elements (Lidl–Niederreiter, Theorem 2.14).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 2.14 and Theorem 1.46. Mathlib: `FiniteField.frobenius_pow`,
--   `GaloisField` and `IntermediateField.fixedField`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Data.Nat.Primality using (Prime)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import LinearAlgebra.FiniteFieldTower as FFT
module LinearAlgebra.FiniteFieldSubfield {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (e : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f e)
  where

open import Data.Nat.Base using (zero; suc; _*_; _^_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open FFT isFieldF inverseF 1≢0F using (module Tower)
open Tower f e I
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open TowerExtension f e I using (module Frobenius; multF)

private
  K-ring : CommutativeRing _ _
  K-ring = record { isCommutativeRing = isField }
  open CommutativeRing K-ring using (*-comm; *-assoc; *-identityʳ)
  open CommutativeRing K-ring using (-‿inverseˡ)
  open import Algebra.Properties.Group (AbelianGroup.group (CommutativeRing.+-abelianGroup K-ring)) using (inverseˡ-unique)

-- φ^r.
frob^ : ℕ → K → K
frob^ zero    x = x
frob^ (suc r) x = frob (frob^ r x)

frob^-pow : ∀ r x → frob^ r x ≡ pow (q ^ r) x
frob^-pow zero    x = sym (CommutativeRing.*-identityʳ K-ring x)
frob^-pow (suc r) x = trans (cong frob (frob^-pow r x))
  (trans (pow-pow (q ^ r) q x) (cong (λ m → pow m x) (ℕP.*-comm (q ^ r) q)))

-- x lies in the fixed field of φ^r.
Subfield : ℕ → K → Set
Subfield r x = frob^ r x ≡ x

module Closure (p k : ℕ) (prime : Prime p) (card-F : q ≡ p ^ k)
  (char-F : multF p 𝟙 ≡ 𝟘) where

  open Frobenius p k prime card-F char-F using (frob-+; frob-*; frob-embed)

  frob^-+ : ∀ r x y → frob^ r (x +K y) ≡ frob^ r x +K frob^ r y
  frob^-+ zero    x y = refl
  frob^-+ (suc r) x y = trans (cong frob (frob^-+ r x y)) (frob-+ _ _)

  frob^-* : ∀ r x y → frob^ r (x *K y) ≡ frob^ r x *K frob^ r y
  frob^-* zero    x y = refl
  frob^-* (suc r) x y = trans (cong frob (frob^-* r x y)) (frob-* _ _)

  frob^-embed : ∀ r a → frob^ r (embed a) ≡ embed a
  frob^-embed zero    a = refl
  frob^-embed (suc r) a = trans (cong frob (frob^-embed r a)) (frob-embed a)

  embed-subfield : ∀ r a → Subfield r (embed a)
  embed-subfield = frob^-embed

  zero-subfield : ∀ r → Subfield r 0K
  zero-subfield r = trans (cong (frob^ r) (sym embed-zero)) (trans (frob^-embed r 𝟘) embed-zero)

  one-subfield : ∀ r → Subfield r 1K
  one-subfield r = frob^-embed r 𝟙

  +-subfield : ∀ r {x y} → Subfield r x → Subfield r y → Subfield r (x +K y)
  +-subfield r sx sy = trans (frob^-+ r _ _) (cong₂ _+K_ sx sy)

  *-subfield : ∀ r {x y} → Subfield r x → Subfield r y → Subfield r (x *K y)
  *-subfield r sx sy = trans (frob^-* r _ _) (cong₂ _*K_ sx sy)

  neg-subfield : ∀ r {x} → Subfield r x → Subfield r (-K x)
  neg-subfield r {x} sx = trans (inverseˡ-unique (frob^ r (-K x)) (frob^ r x)
      (trans (sym (frob^-+ r _ _)) (trans (cong (frob^ r) (-‿inverseˡ x)) (zero-subfield r))))
    (cong -K_ sx)

  -- If x·y = 1 and x is fixed, then so is y: φ^r y is also an inverse of x.
  inverse-subfield : ∀ r {x y} → Subfield r x → x *K y ≡ 1K → Subfield r y
  inverse-subfield r {x} {y} sx xy = begin
    frob^ r y                    ≡⟨ sym (*-identityʳ _) ⟩
    frob^ r y *K 1K              ≡⟨ cong (frob^ r y *K_) (sym xy) ⟩
    frob^ r y *K (x *K y)        ≡⟨ sym (*-assoc _ _ _) ⟩
    (frob^ r y *K x) *K y        ≡⟨ cong (λ z → (frob^ r y *K z) *K y) (sym sx) ⟩
    (frob^ r y *K frob^ r x) *K y ≡⟨ cong (_*K y) (*-comm _ _) ⟩
    (frob^ r x *K frob^ r y) *K y ≡⟨ cong (_*K y) (sym (frob^-* r x y)) ⟩
    frob^ r (x *K y) *K y        ≡⟨ cong (λ z → frob^ r z *K y) xy ⟩
    frob^ r 1K *K y              ≡⟨ cong (_*K y) (one-subfield r) ⟩
    1K *K y                      ≡⟨ CommutativeRing.*-identityˡ K-ring y ⟩
    y                            ∎
    where open Relation.Binary.PropositionalEquality.≡-Reasoning
          import Relation.Binary.PropositionalEquality
