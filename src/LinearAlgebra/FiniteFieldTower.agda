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
open import LinearAlgebra.FiniteFieldTowerPowers using (module Powers)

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
  open import Algebra.Polynomial.Base isFieldF using (Poly; const; _≈ₚ_; _*ₚ_; ≈-head; ≈-trans; coeffs)
  open import Algebra.Polynomial.Congruence isFieldF using (_≈[_]_; ≈⇒≈[]; mod-trans; mod-sym; mod-+; mod-*; power; Diff)
  open import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF using (unique-representative; const-*)

  -- The representatives of F[X]/(f) and their field structure.
  Elem : Set
  Elem = MQ.Elem f-degree

  open MQ using (norm; toP; norm-correct; norm-unique; norm-toP; _+ₖ_; _*ₖ_; -ₖ_; 0ₖ; 1ₖ)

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

  ------------------------------------------------------------------------
  -- X^(qⁿ) ≡ X modulo f: the Frobenius identity of K, read in F[X]/(f).
  --
  -- Let Xe = X mod f ∈ F[X]/(f), with the representative Xp = X. Powers of Xe are taken in
  -- Elem; their representatives are the powers of Xp modulo f (`powE-toP`). The map `encode`
  -- is a bijection that preserves products, so the identity x^(qⁿ) = x in K (`frobenius-qⁿ`)
  -- gives powE (qⁿ) Xe ≡ Xe in Elem (`frobE`). Hence X^(qⁿ) ≈ X modulo f.
  -- Reference: Lidl and Niederreiter, Finite Fields, 2nd ed., Theorem 2.14 (x^(qⁿ) = x in F_{qⁿ};
  -- an irreducible f of degree n divides X^(qⁿ) − X).

  private
    module PK = Powers isField

    powE : ℕ → Elem → Elem
    powE k x = foldr (_*ₖ_ f-degree) (1ₖ f-degree) (replicate k x)

    encode-inj : ∀ {a b} → encode a ≡ encode b → a ≡ b
    encode-inj {a} {b} eq = trans (sym (Inverse.strictlyInverseˡ enumerate a))
      (trans (cong (Inverse.to enumerate) eq) (Inverse.strictlyInverseˡ enumerate b))

    encode-pow : ∀ k x → encode (powE k x) ≡ pow k (encode x)
    encode-pow k x = PK.pow-hom encode refl encode-* k x

    frobE : ∀ x → powE (q ^ n) x ≡ x
    frobE x = encode-inj (trans (encode-pow (q ^ n) x) (frobenius-qⁿ (encode x)))

    -- Representatives of powers of x are the powers of a representative of x.
    powE-toP : ∀ k x P → toP f-degree x ≈[ f ] P → toP f-degree (powE k x) ≈[ f ] power P k
    powE-toP zero x P _ = norm-correct f-degree (const 𝟙)
    powE-toP (suc k) x P h = mod-trans (norm-correct f-degree (toP f-degree x *ₚ toP f-degree (powE k x)))
      (mod-* h (powE-toP k x P h))

    Xp : Poly
    Xp = 𝟘 L.∷ 𝟙 L.∷ L.[]

    Xe : Elem
    Xe = norm f-degree Xp

  -- X^(qⁿ) ≈ X modulo f.
  X-frobenius : power Xp (q ^ n) ≈[ f ] Xp
  X-frobenius = mod-trans (mod-sym (Relation.Binary.PropositionalEquality.subst (λ z → toP f-degree z ≈[ f ] power Xp (q ^ n)) (frobE Xe)
      (powE-toP (q ^ n) Xe Xp (norm-correct f-degree Xp))))
    (norm-correct f-degree Xp)

  -- The irreducible f divides X^(qⁿ) − X in F_q[X].
  X-frobenius-divides : Diff f (power Xp (q ^ n)) Xp
  X-frobenius-divides = _≈[_]_.difference X-frobenius

  -- The identity x^k = x for every x, for an exponent k; then X^k ≈ X modulo f. The case
  -- k = qⁿ is `X-frobenius`. Here k = qⁿ·m gives the Frobenius identity of F_{q^(n·m)}.
  X-frobenius-pow : ∀ k → (∀ x → pow k x ≡ x) → power Xp k ≈[ f ] Xp
  X-frobenius-pow k hk = mod-trans (mod-sym (Relation.Binary.PropositionalEquality.subst
      (λ z → toP f-degree z ≈[ f ] power Xp k) (frobE-k Xe) (powE-toP k Xe Xp (norm-correct f-degree Xp))))
    (norm-correct f-degree Xp)
    where
    frobE-k : ∀ x → powE k x ≡ x
    frobE-k x = encode-inj (trans (encode-pow k x) (hk (encode x)))

  pow-one : ∀ x → pow 1 x ≡ x
  pow-one x = IsCommutativeRing.*-identityʳ isField x

  -- x^(qⁿ·m) = x for every x ∈ K and every m: in K = F_{q^n}, the Frobenius φ^n is the identity
  -- on F_{q^(n·m)}, so the m-fold iterate of x ↦ x^(qⁿ) is the identity.
  frob-period : ∀ m x → pow (q ^ (n * m)) x ≡ x
  frob-period zero x = trans (cong (λ k → pow (q ^ k) x) (ℕP.*-zeroʳ n)) (pow-one x)
  frob-period (suc m) x = trans (cong (λ k → pow k x) (trans (cong (q ^_) (ℕP.*-suc n m))
      (ℕP.^-distribˡ-+-* q n (n * m))))
    (trans (sym (pow-pow (q ^ n) (q ^ (n * m)) x))
      (trans (frob-period m (pow (q ^ n) x)) (frobenius-qⁿ x)))

  -- X^(qⁿ·m) ≈ X modulo f: f divides X^(qⁿᵐ) − X.
  X-frobenius-period-divides : ∀ m → Diff f (power Xp (q ^ (n * m))) Xp
  X-frobenius-period-divides m = _≈[_]_.difference (X-frobenius-pow (q ^ (n * m)) (frob-period m))
