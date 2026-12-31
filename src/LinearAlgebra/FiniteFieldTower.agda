{-# OPTIONS --safe --without-K #-}
-- The field with qⁿ elements as F_q[X]/(f) on Fin (qⁿ).
--
-- Let F be a field on Fin q and f ∈ F[X] irreducible of degree n = e + 1
-- (supplied as a witness; existence is not proved here). Then
--   * `Elem` = Vec (Fin q) n, the canonical representatives of F[X]/(f)
--     (`Algebra.Polynomial.MonogenicQuotient`), is a field;
--   * `enumerate` : Fin (qⁿ) ↔ Elem, so `isField` transports the field to
--     Fin (qⁿ) (`LinearAlgebra.FiniteFieldTransport`): the extension has
--     exactly qⁿ elements by construction;
--   * `frobenius-qⁿ` : x^(qⁿ) = x for every x (instance of
--     `LinearAlgebra.FiniteFieldFrobenius`);
--   * `frob` : x ↦ x^q is a permutation of Fin (qⁿ) (`frob-permutation`),
--     with inverse x ↦ x^(q^e), because (x^q)^(q^e) = x^(qⁿ) = x; no
--     additivity of Frobenius is needed for bijectivity;
--   * `embed` : F → F_{qⁿ}, a ← a mod f, is an injective ring map and its
--     image is fixed by `frob` (`embed-fixed`).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 1.86 (F[X]/(f) is a field with qⁿ elements), Lemma 2.3 and
--   Theorem 2.14. Mathlib: `GaloisField`, `FiniteField.pow_card`,
--   `FiniteField.pow_card_pow`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FiniteFieldTower {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (zero; _*_; _+_; _^_)
import Data.Nat.Properties as ℕP
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_; *↔×)
open import Data.Fin.Permutation using (Permutation; permutation)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base as L using ()
open import Data.List.Base using (foldr; replicate)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans; ↔-sym)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Polynomial.MonogenicQuotient
import LinearAlgebra.FiniteFieldTransport
import LinearAlgebra.FiniteFieldFrobenius

------------------------------------------------------------------------
-- Vectors of length k over Fin q are enumerated by Fin (q^k).

enumerate-vec : ∀ k → Fin (q ^ k) ↔ Vec (Fin q) k
enumerate-vec zero = mk↔ₛ′ (λ _ → []) (λ _ → F.zero) (λ { [] → refl }) (λ { F.zero → refl ; (F.suc ()) })
enumerate-vec (suc k) = ↔-trans *↔× (mk↔ₛ′ cons uncons cons-uncons uncons-cons)
  where
  V = enumerate-vec k
  open Inverse V using (to; from; strictlyInverseˡ; strictlyInverseʳ)
  cons : Fin q × Fin (q ^ k) → Vec (Fin q) (suc k)
  cons (x , i) = x ∷ to i
  uncons : Vec (Fin q) (suc k) → Fin q × Fin (q ^ k)
  uncons (x ∷ w) = x , from w
  cons-uncons : ∀ v → cons (uncons v) ≡ v
  cons-uncons (x ∷ w) = cong (x ∷_) (strictlyInverseˡ w)
  uncons-cons : ∀ p → uncons (cons p) ≡ p
  uncons-cons (x , i) = cong (x ,_) (strictlyInverseʳ i)

------------------------------------------------------------------------
-- Powers x^k = x·…·x in a commutative ring with propositional equality.

module Powers {A : Set} {_+_ _·_ : A → A → A} { -_ : A → A} {0# 1# : A}
  (R : IsCommutativeRing _≡_ _+_ _·_ -_ 0# 1#) where
  private
    CR : CommutativeRing _ _
    CR = record { isCommutativeRing = R }
  open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring CR)
    using (^-assocʳ) renaming (_^_ to _^R_)

  pow : ℕ → A → A
  pow k x = foldr _·_ 1# (replicate k x)

  pow≡^ : ∀ k x → pow k x ≡ x ^R k
  pow≡^ zero x = refl
  pow≡^ (suc k) x = cong (x ·_) (pow≡^ k x)

  -- (x^a)^b = x^(a·b).
  pow-pow : ∀ a b x → pow b (pow a x) ≡ pow (a * b) x
  pow-pow a b x = trans (pow≡^ b (pow a x)) (trans (cong (_^R b) (pow≡^ a x))
    (trans (^-assocʳ x a b) (sym (pow≡^ (a * b) x))))

  -- Multiplicative maps preserving 1 commute with powers.
  pow-hom : ∀ {B : Set} {_∙_ : B → B → B} {ε : B} (h : B → A) →
    h ε ≡ 1# → (∀ x y → h (x ∙ y) ≡ h x · h y) →
    ∀ k x → h (foldr _∙_ ε (replicate k x)) ≡ pow k (h x)
  pow-hom h h1 h· zero x = h1
  pow-hom {_∙_ = _∙_} h h1 h· (suc k) x = trans (h· x _) (cong (h x ·_) (pow-hom {_∙_ = _∙_} h h1 h· k x))

------------------------------------------------------------------------
-- The extension.

open import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF public
  using (Irreducible)

module Tower (f : List (Fin q)) (e : ℕ) (I : Irreducible f e) where

  n : ℕ
  n = suc e

  open Irreducible I using (f-degree)
  private
    module MQ = Algebra.Polynomial.MonogenicQuotient isFieldF _≟_ inverseF f {n}
    module MF = MQ.Field f-degree I
  open import Algebra.Polynomial.Base isFieldF using (const; _≈ₚ_; ≈-head; ≈-trans; coeffs)
  open import Algebra.Polynomial.Congruence isFieldF using (_≈[_]_; ≈⇒≈[]; mod-trans; mod-sym; mod-+; mod-*)
  open import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF using (unique-representative; const-*)

  -- The representatives of F[X]/(f) and their field structure.
  Elem : Set
  Elem = MQ.Elem f-degree

  open MQ using (norm; toP; norm-correct; norm-unique; _+ₖ_; _*ₖ_; -ₖ_; 0ₖ; 1ₖ)

  isFieldA : IsCommutativeRing _≡_ (_+ₖ_ f-degree) (_*ₖ_ f-degree) (-ₖ_ f-degree) (0ₖ f-degree) (1ₖ f-degree)
  isFieldA = MQ.isCommutativeRing f-degree

  inverseA : ∀ x → x ≢ 0ₖ f-degree → ∃ λ y → _*ₖ_ f-degree x y ≡ 1ₖ f-degree
  inverseA = MF.inverseₖ

  -- The base field embeds: a ↦ a mod f.
  embedA : Fin q → Elem
  embedA a = norm f-degree (const a)

  private
    open IsCommutativeRing isFieldF using () renaming (*-comm to *F-comm)
    ≤n : ∀ (a : Fin q) → Data.List.Base.length (const a) Data.Nat.Base.≤ n
    ≤n a = Data.Nat.Base.s≤s Data.Nat.Base.z≤n
    import Data.List.Base

  embedA-injective : ∀ {a b} → embedA a ≡ embedA b → a ≡ b
  embedA-injective {a} {b} eq = ≈-head (unique-representative f-degree (≤n a) (≤n b)
    (mod-trans (mod-sym (norm-correct f-degree (const a)))
      (Relation.Binary.PropositionalEquality.subst (λ v → toP f-degree v ≈[ f ] const b) (sym eq) (norm-correct f-degree (const b)))))
    where import Relation.Binary.PropositionalEquality

  embedA-add : ∀ a b → embedA (a ⊕ b) ≡ _+ₖ_ f-degree (embedA a) (embedA b)
  embedA-add a b = norm-unique f-degree (mod-sym (mod-+ (norm-correct f-degree (const a)) (norm-correct f-degree (const b))))

  embedA-mul : ∀ a b → embedA (a ⊗ b) ≡ _*ₖ_ f-degree (embedA a) (embedA b)
  embedA-mul a b = norm-unique f-degree (mod-sym (mod-trans (mod-* (norm-correct f-degree (const a)) (norm-correct f-degree (const b)))
    (≈⇒≈[] (const-* a (const b)))))

  embedA-one : embedA 𝟙 ≡ 1ₖ f-degree
  embedA-one = refl

  embedA-zero : embedA 𝟘 ≡ 0ₖ f-degree
  embedA-zero = norm-unique f-degree (≈⇒≈[] {f} {const 𝟘} {L.[]} (coeffs λ { zero → refl ; (suc k) → refl }))

  nontrivialA : 1ₖ f-degree ≢ 0ₖ f-degree
  nontrivialA eq = 1≢0F (embedA-injective (trans embedA-one (trans eq (sym embedA-zero))))

  ------------------------------------------------------------------------
  -- Transport to Fin (qⁿ).

  enumerate : Fin (q ^ n) ↔ Elem
  enumerate = enumerate-vec n

  private
    module T = LinearAlgebra.FiniteFieldTransport isFieldA inverseA nontrivialA (↔-sym enumerate)

  open T public using (isField; inverse; nontrivial; encode-+; encode-*)
    renaming (_⊕_ to _+K_; _⊗_ to _*K_; ⊖_ to -K_; 𝟘 to 0K; 𝟙 to 1K)

  K : Set
  K = Fin (q ^ n)

  encode : Elem → K
  encode = Inverse.from enumerate

  open Powers isField public using (pow; pow-pow)
  private module PF = Powers isFieldF

  -- Every element of F_{qⁿ} satisfies x^(qⁿ) = x.
  frobenius-qⁿ : ∀ x → pow (q ^ n) x ≡ x
  frobenius-qⁿ = LinearAlgebra.FiniteFieldFrobenius.frobenius isField inverse nontrivial

  -- The q-power Frobenius and its inverse x ↦ x^(q^e).
  frob frob⁻¹ : K → K
  frob = pow q
  frob⁻¹ = pow (q ^ e)

  frob⁻¹-frob : ∀ x → frob⁻¹ (frob x) ≡ x
  frob⁻¹-frob x = trans (pow-pow q (q ^ e) x) (frobenius-qⁿ x)

  frob-frob⁻¹ : ∀ x → frob (frob⁻¹ x) ≡ x
  frob-frob⁻¹ x = trans (pow-pow (q ^ e) q x)
    (trans (cong (λ k → pow k x) (ℕP.*-comm (q ^ e) q)) (frobenius-qⁿ x))

  frob-permutation : Permutation (q ^ n) (q ^ n)
  frob-permutation = permutation frob frob⁻¹ frob-frob⁻¹ frob⁻¹-frob

  -- The embedded base field on Fin (qⁿ); it is fixed by Frobenius.
  embed : Fin q → K
  embed a = encode (embedA a)

  embed-injective : ∀ {a b} → embed a ≡ embed b → a ≡ b
  embed-injective eq = embedA-injective (trans (sym (Inverse.strictlyInverseˡ enumerate _))
    (trans (cong (Inverse.to enumerate) eq) (Inverse.strictlyInverseˡ enumerate _)))

  embed-add : ∀ a b → embed (a ⊕ b) ≡ embed a +K embed b
  embed-add a b = trans (cong encode (embedA-add a b)) (encode-+ (embedA a) (embedA b))

  embed-mul : ∀ a b → embed (a ⊗ b) ≡ embed a *K embed b
  embed-mul a b = trans (cong encode (embedA-mul a b)) (encode-* (embedA a) (embedA b))

  embed-one : embed 𝟙 ≡ 1K
  embed-one = refl

  embed-zero : embed 𝟘 ≡ 0K
  embed-zero = cong encode embedA-zero

  embed-fixed : ∀ a → frob (embed a) ≡ embed a
  embed-fixed a = trans (sym (Powers.pow-hom isField embed embed-one embed-mul q a))
    (cong embed (LinearAlgebra.FiniteFieldFrobenius.frobenius isFieldF inverseF 1≢0F a))
