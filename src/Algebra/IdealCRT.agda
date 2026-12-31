{-# OPTIONS --safe --without-K #-}
-- The Chinese remainder theorem for pairwise comaximal ideals of a commutative ring.
--
-- Ideals are predicates closed under the ideal operations (`Algebra.MinorIdealPower.IsIdeal`). Ideals I and J are
-- comaximal if a + b = 1 for some a ∈ I and b ∈ J (`Comaximal`). Results, for ideals I₁, …, Iₙ that are pairwise
-- comaximal:
--   * `basis`, `basis-≡1`, `basis-∈`: there are e₁, …, eₙ with eᵢ ≡ 1 mod Iᵢ and eᵢ ∈ Iⱼ for j ≠ i; eᵢ = ∏_{j≠i} bᵢⱼ, where
--     aᵢⱼ + bᵢⱼ = 1, aᵢⱼ ∈ Iᵢ, bᵢⱼ ∈ Iⱼ;
--   * `crt`: for every r₁, …, rₙ there is x with x ≡ rᵢ mod Iᵢ for all i, namely x = Σ rᵢeᵢ. So
--     R → R/I₁ × ⋯ × R/Iₙ is surjective; its kernel is I₁ ∩ ⋯ ∩ Iₙ by definition, which gives
--     R/(I₁ ∩ ⋯ ∩ Iₙ) ≅ R/I₁ × ⋯ × R/Iₙ;
--   * `intersection⊆product`: for comaximal I, J, every x ∈ I ∩ J lies in the product ideal IJ, as x = xa + xb.
-- References: M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra, Addison-Wesley, 1969,
--   Proposition 1.10; S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter II, Theorem 2.1; Mathlib
--   `Ideal.quotientInfRingEquivPiQuotient` (Mathlib/RingTheory/Ideal/Quotient/Operations.lean,
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b). Constructive counterpart: the preimage x is computed from the
--   comaximality witnesses.
-- Related: agda-module-theory `Algebra.ComaximalCRT.crt` derives the same gluing from a CRT for subgroups
--   (`Algebra.LinearCRT`); this module gives the explicit basis eᵢ and lies below agda-module-theory.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.IdealCRT {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Algebra.MinorIdealPower R using (IsIdeal; sum-ideal)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; _:-_; con)
open import Data.Integer.Base using (+_)

-- x ≡ y modulo the ideal P.
_≡_mod_ : ∀ {κ} → Carrier → Carrier → (Carrier → Set κ) → Set κ
x ≡ y mod P = P (x - y)

record Comaximal {κ} (I J : Carrier → Set κ) : Set (c ⊔ ℓ ⊔ κ) where
  constructor comaximal
  field
    left right : Carrier
    left∈ : I left
    right∈ : J right
    sum≈1 : left + right ≈ 1#

private
  prod : ∀ {n} → (Fin n → Carrier) → Carrier
  prod {zero} f = 1#
  prod {suc n} f = f Fin.zero * prod (f ∘ Fin.suc)

module _ {κ} {P : Carrier → Set κ} (ideal : IsIdeal P) where
  open IsIdeal ideal

  private
    mul-right : ∀ {x} y → P x → P (x * y)
    mul-right {x} y h = resp (*-comm y x) (scale y h)

  -- A product with one factor in P lies in P.
  prod-∈ : ∀ {n} (f : Fin n → Carrier) i → P (f i) → P (prod f)
  prod-∈ f Fin.zero h = mul-right _ h
  prod-∈ f (Fin.suc i) h = scale (f Fin.zero) (prod-∈ (f ∘ Fin.suc) i h)

  -- A product of factors ≡ 1 is ≡ 1.
  prod-≡1 : ∀ {n} (f : Fin n → Carrier) → (∀ i → f i ≡ 1# mod P) → prod f ≡ 1# mod P
  prod-≡1 {zero} f h = resp (sym (-‿inverseʳ 1#)) zero∈
  prod-≡1 {suc n} f h = resp
    (solve 2 (λ u v → (u :- con (+ 1)) :* v :+ (v :- con (+ 1)) := u :* v :- con (+ 1)) refl (f Fin.zero) (prod (f ∘ Fin.suc)))
    (add (mul-right _ (h Fin.zero)) (prod-≡1 (f ∘ Fin.suc) (h ∘ Fin.suc)))

-- Changing one term of a sum by − c changes the sum by − c.
sum-adjust : ∀ {n} (f : Fin n → Carrier) k x (g : Fin n → Carrier) →
  (∀ i → ¬ i P.≡ k → g i ≈ f i) → g k ≈ f k - x → sum g ≈ sum f - x
sum-adjust {suc n} f Fin.zero x g off on = begin
  g Fin.zero + sum (g ∘ Fin.suc) ≈⟨ +-cong on (sum-cong-≋ (λ i → off (Fin.suc i) (λ ()))) ⟩
  (f Fin.zero - x) + sum (f ∘ Fin.suc) ≈⟨ solve 3 (λ a c s → (a :- c) :+ s := (a :+ s) :- c) refl (f Fin.zero) x _ ⟩
  sum f - x ∎
  where open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋)
sum-adjust {suc n} f (Fin.suc k) x g off on = begin
  g Fin.zero + sum (g ∘ Fin.suc) ≈⟨ +-cong (off Fin.zero (λ ())) (sum-adjust (f ∘ Fin.suc) k x (g ∘ Fin.suc) (λ i ne → off (Fin.suc i) (λ eq → ne (Fin-suc-injective eq))) on) ⟩
  f Fin.zero + (sum (f ∘ Fin.suc) - x) ≈⟨ sym (+-assoc _ _ _) ⟩
  sum f - x ∎
  where open import Data.Fin.Properties using () renaming (suc-injective to Fin-suc-injective)

module _ {κ} {n : ℕ} (I : Fin n → Carrier → Set κ) (ideal : ∀ i → IsIdeal (I i))
  (cm : ∀ i j → ¬ i P.≡ j → Comaximal (I i) (I j)) where

  private
    -- bᵢⱼ for j ≠ i, and 1 for j = i.
    factor : Fin n → Fin n → Carrier
    factor i j with i ≟ j
    ... | yes _ = 1#
    ... | no ne = Comaximal.right (cm i j ne)

    factor-≡1 : ∀ i j → factor i j ≡ 1# mod I i
    factor-≡1 i j with i ≟ j
    ... | yes _ = IsIdeal.resp (ideal i) (sym (-‿inverseʳ 1#)) (IsIdeal.zero∈ (ideal i))
    -- b − 1 = −a.
    ... | no ne = IsIdeal.resp (ideal i) eq (IsIdeal.scale (ideal i) (- 1#) (Comaximal.left∈ C))
      where
      C = cm i j ne
      eq : - 1# * Comaximal.left C ≈ Comaximal.right C - 1#
      eq = begin
        - 1# * Comaximal.left C ≈⟨ solve 2 (λ a b → (:- con (+ 1)) :* a := b :- (a :+ b)) refl (Comaximal.left C) (Comaximal.right C) ⟩
        Comaximal.right C - (Comaximal.left C + Comaximal.right C) ≈⟨ +-congˡ (-‿cong (Comaximal.sum≈1 C)) ⟩
        Comaximal.right C - 1# ∎

    factor-∈ : ∀ i j → ¬ i P.≡ j → I j (factor i j)
    factor-∈ i j ne′ with i ≟ j
    ... | yes eq = ⊥-elim (ne′ eq)
    ... | no ne = Comaximal.right∈ (cm i j ne)

  basis : Fin n → Carrier
  basis i = prod (factor i)

  basis-≡1 : ∀ i → basis i ≡ 1# mod I i
  basis-≡1 i = prod-≡1 (ideal i) (factor i) (factor-≡1 i)

  basis-∈ : ∀ i j → ¬ i P.≡ j → I j (basis i)
  basis-∈ i j ne = prod-∈ (ideal j) (factor i) j (factor-∈ i j ne)

  -- x = Σ rᵢeᵢ.
  crt-solution : (Fin n → Carrier) → Carrier
  crt-solution r = sum (λ i → r i * basis i)

  crt : ∀ (r : Fin n → Carrier) k → crt-solution r ≡ r k mod I k
  crt r k = IsIdeal.resp (ideal k) split (sum-ideal (ideal k) _ each)
    where
    -- Term i of Σ rᵢeᵢ − rₖ, with the − rₖ moved into term k.
    term : Fin n → Carrier
    term i with i ≟ k
    ... | yes _ = r i * (basis i - 1#)
    ... | no _ = r i * basis i

    each : ∀ i → I k (term i)
    each i with i ≟ k
    ... | yes P.refl = IsIdeal.scale (ideal k) (r k) (basis-≡1 k)
    ... | no ne = IsIdeal.scale (ideal k) (r i) (basis-∈ i k ne)

    split : sum term ≈ crt-solution r - r k
    split = sum-adjust (λ i → r i * basis i) k (r k) term off on
      where
      off : ∀ i → ¬ i P.≡ k → term i ≈ r i * basis i
      off i ne with i ≟ k
      ... | yes eq = ⊥-elim (ne eq)
      ... | no _ = refl
      on : term k ≈ r k * basis k - r k
      on with k ≟ k
      ... | yes _ = solve 2 (λ x e → x :* (e :- con (+ 1)) := x :* e :- x) refl (r k) (basis k)
      ... | no ne = ⊥-elim (ne P.refl)

------------------------------------------------------------------------
-- Intersection and product of two comaximal ideals

-- The product ideal IJ: generated by the products ab with a ∈ I, b ∈ J.
data Product {κ} (I J : Carrier → Set κ) : Carrier → Set (c ⊔ ℓ ⊔ κ) where
  gen : ∀ {a b} → I a → J b → Product I J (a * b)
  zero′ : Product I J 0#
  add′ : ∀ {x y} → Product I J x → Product I J y → Product I J (x + y)
  scale′ : ∀ r {x} → Product I J x → Product I J (r * x)
  resp′ : ∀ {x y} → x ≈ y → Product I J x → Product I J y

Product-ideal : ∀ {κ} (I J : Carrier → Set κ) → IsIdeal (Product I J)
Product-ideal I J = record { resp = resp′ ; zero∈ = zero′ ; add = add′ ; scale = scale′ }

-- x = x(a + b) = xa + xb, and xa = a·x ∈ IJ (x ∈ J), xb ∈ IJ (x ∈ I).
intersection⊆product : ∀ {κ} {I J : Carrier → Set κ} → Comaximal I J → ∀ {x} → I x → J x → Product I J x
intersection⊆product {I = I} {J} (comaximal a b a∈ b∈ e) {x} x∈I x∈J = resp′ eq (add′ (gen a∈ x∈J) (gen x∈I b∈))
  where
  eq : a * x + x * b ≈ x
  eq = begin
    a * x + x * b ≈⟨ solve 3 (λ a b x → a :* x :+ x :* b := x :* (a :+ b)) refl a b x ⟩
    x * (a + b) ≈⟨ *-congˡ e ⟩
    x * 1# ≈⟨ *-identityʳ x ⟩
    x ∎
