{-# OPTIONS --safe --without-K #-}
-- Uniqueness of finite fields of the same size, with an explicit isomorphism.
--
-- Let f and g be irreducible of degree n over F_q, with K_f = F_q[X]/(f) and K_g = F_q[X]/(g) of size qⁿ.
-- Let α ∈ K_g be a root of mapP f (`RootInExtension.root-in-extension`). The evaluation
--   Φ : K_f → K_g,  Φ(x) = eval (mapP (toP x)) α
-- is well defined on classes mod f (`mod-eval`), and it is
--   * additive and multiplicative, with Φ(1) = 1 and Φ(embed a) = embed a (`Eval`);
--   * injective: if Φ(x) = Φ(y) and f does not divide toP x − toP y, the inverse of that
--     difference mod f gives 1 = 0 in K_g (`Φ-inj`);
--   * bijective: an injective map between finite sets of equal size is surjective (`inj-surj`).
-- Hence Ψ = Φ ∘ (decode of K_f) is an isomorphism of F_q-algebras K_f → K_g (`uniqueness`).
-- The construction uses only the root α, so every choice of root gives one isomorphism.
-- References: Lidl and Niederreiter, Finite Fields, 2nd ed., Theorem 2.5 (uniqueness of finite fields
-- of order qⁿ) and Theorem 1.86 (the minimal polynomial and the isomorphism F_q[X]/(f) ≅ F_(qⁿ)).

open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Properties using (_≟_; any?; pigeonhole; punchOut-injective; <⇒≢)
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Function.Bundles using (Inverse)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldUniqueness {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (e : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f e)
  (g : List (Fin q)) (J : FFT.Irreducible isFieldF inverseF 1≢0F g e)
  where

import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g e J as BC
import LinearAlgebra.FiniteFieldRootInExtension isFieldF inverseF 1≢0F f e I g e J as RIE
import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.Congruence isFieldF as CF
import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF as MF
import Algebra.Polynomial.MonogenicQuotient
module TF = FFT.Tower isFieldF inverseF 1≢0F f e I
module TG = FFT.Tower isFieldF inverseF 1≢0F g e J
module MQ = Algebra.Polynomial.MonogenicQuotient isFieldF _≟_ inverseF f {ℕ.suc e}
import Algebra.Polynomial.Base TG.isField as PK

------------------------------------------------------------------------
-- Pigeonhole: an injective map Fin N → Fin N is surjective.

private
  -- If the value t is missed, the punched map Fin (suc m) → Fin m is injective on a pair with a < b.
  missing-contra : ∀ m (g′ : Fin (suc m) → Fin (suc m))
    → (∀ {i j} → g′ i ≡ g′ j → i ≡ j) → (t : Fin (suc m))
    → ¬ (∃ λ i → g′ i ≡ t) → ⊥
  missing-contra m g′ inj t ¬p
    with a , b , a<b , eqf ← pigeonhole (Data.Nat.Properties.n<1+n m) (λ i → F.punchOut {i = t} {j = g′ i} (λ e → ¬p (i , sym e)))
    = <⇒≢ a<b (inj (punchOut-injective (λ e → ¬p (a , sym e)) (λ e → ¬p (b , sym e)) eqf))

  inj-surj : ∀ N (g′ : Fin N → Fin N) → (∀ {i j} → g′ i ≡ g′ j → i ≡ j)
    → ∀ t → ∃ λ i → g′ i ≡ t
  inj-surj ℕ.zero _ _ ()
  inj-surj (suc m) g′ inj t with any? (λ i → g′ i ≟ t)
  ... | yes p = p
  ... | no ¬p = ⊥-elim (missing-contra m g′ inj t ¬p)

------------------------------------------------------------------------
-- Arithmetic in K_g that the evaluation needs.

private
  module KR = IsCommutativeRing TG.isField

  neg-cancel : ∀ {a b} → a TG.+K (TG.-K b) ≡ TG.0K → a ≡ b
  neg-cancel {a} {b} h = BC.neg-unique (trans (KR.+-comm (TG.-K b) a) h) (KR.-‿inverseˡ b)

  -- c = c + c forces c = 0 in a field of characteristic arbitrary (the additive group is a group).
  c-zero : ∀ c → c ≡ c TG.+K c → c ≡ TG.0K
  c-zero c hc = trans (sym E1) (trans (cong (TG._+K_ (TG.-K c)) (sym hc)) (KR.-‿inverseˡ c))
    where
    E1 : (TG.-K c) TG.+K (c TG.+K c) ≡ c
    E1 = trans (sym (KR.+-assoc (TG.-K c) c c))
           (trans (cong (λ z → TG._+K_ z c) (KR.-‿inverseˡ c)) (KR.+-identityˡ c))

  mul-zeroʳ : ∀ x → x TG.*K TG.0K ≡ TG.0K
  mul-zeroʳ x = c-zero (x TG.*K TG.0K)
    (trans (cong (TG._*K_ x) (sym (KR.+-identityˡ TG.0K))) (KR.distribˡ x TG.0K TG.0K))

------------------------------------------------------------------------
-- The evaluation at a root α of mapP f.

module Eval (α : TG.K) (root : PK.eval (BC.mapP f) α ≡ TG.0K) where

  fd = MF.Irreducible.f-degree I

  -- The evaluation map K_f → K_g.
  Φ : TF.Elem → TG.K
  Φ x = PK.eval (BC.mapP (MQ.toP fd x)) α

  eval-plus : ∀ p r → PK.eval (BC.mapP (p PF.+ₚ r)) α ≡ PK.eval (BC.mapP p) α TG.+K PK.eval (BC.mapP r) α
  eval-plus p r = trans (PK.eval-cong α (BC.map-+ p r)) (PK.eval-+ (BC.mapP p) (BC.mapP r) α)

  eval-times : ∀ p r → PK.eval (BC.mapP (p PF.*ₚ r)) α ≡ PK.eval (BC.mapP p) α TG.*K PK.eval (BC.mapP r) α
  eval-times p r = trans (PK.eval-cong α (BC.map-* p r)) (PK.eval-* (BC.mapP p) (BC.mapP r) α)

  eval-sub : ∀ p r → PK.eval (BC.mapP (p PF.+ₚ (PF.-ₚ_ r))) α
    ≡ PK.eval (BC.mapP p) α TG.+K (TG.-K PK.eval (BC.mapP r) α)
  eval-sub p r = trans (eval-plus p (PF.-ₚ_ r))
    (cong (TG._+K_ (PK.eval (BC.mapP p) α))
      (trans (PK.eval-cong α (BC.map-neg r)) (PK.eval-neg (BC.mapP r) α)))

  eval-const-one : PK.eval (BC.mapP (PF.const 𝟙)) α ≡ TG.1K
  eval-const-one = trans (PK.eval-cong α (BC.map-const 𝟙))
    (trans (PK.eval-const (TG.embed 𝟙) α) TG.embed-one)

  zero-diff : ∀ p r → CF.Diff f p r → PK.eval (BC.mapP (p PF.+ₚ (PF.-ₚ_ r))) α ≡ TG.0K
  zero-diff p r d = trans (PK.eval-cong α (BC.map-cong (PF._∣_.equation d)))
    (trans (PK.eval-cong α (BC.map-* (PF._∣_.quotient d) f))
      (trans (PK.eval-* (BC.mapP (PF._∣_.quotient d)) (BC.mapP f) α)
        (trans (cong (TG._*K_ (PK.eval (BC.mapP (PF._∣_.quotient d)) α)) root) (mul-zeroʳ _))))

  -- Congruent polynomials mod f have equal values under Φ.
  mod-eval : ∀ p r → CF.Diff f p r → PK.eval (BC.mapP p) α ≡ PK.eval (BC.mapP r) α
  mod-eval p r d = neg-cancel (trans (sym (eval-sub p r)) (zero-diff p r d))

  norm-diff : ∀ p → CF.Diff f (MQ.toP fd (MQ.norm fd p)) p
  norm-diff p = CF._≈[_]_.difference (MQ.norm-correct fd p)

  Φ-norm : ∀ p → PK.eval (BC.mapP (MQ.toP fd (MQ.norm fd p))) α ≡ PK.eval (BC.mapP p) α
  Φ-norm p = mod-eval (MQ.toP fd (MQ.norm fd p)) p (norm-diff p)

  Φ-+ : ∀ x y → Φ (MQ._+ₖ_ fd x y) ≡ Φ x TG.+K Φ y
  Φ-+ x y = trans (Φ-norm (MQ.toP fd x PF.+ₚ MQ.toP fd y))
    (eval-plus (MQ.toP fd x) (MQ.toP fd y))

  Φ-* : ∀ x y → Φ (MQ._*ₖ_ fd x y) ≡ Φ x TG.*K Φ y
  Φ-* x y = trans (Φ-norm (MQ.toP fd x PF.*ₚ MQ.toP fd y))
    (eval-times (MQ.toP fd x) (MQ.toP fd y))

  Φ-1 : Φ (MQ.1ₖ fd) ≡ TG.1K
  Φ-1 = trans (Φ-norm (PF.const 𝟙)) eval-const-one

  Φ-embed : ∀ a → Φ (MQ.norm fd (PF.const a)) ≡ TG.embed a
  Φ-embed a = trans (Φ-norm (PF.const a))
    (trans (PK.eval-cong α (BC.map-const a)) (PK.eval-const (TG.embed a) α))

  -- Injectivity. If Φ x = Φ y, then the difference h = toP x − toP y has Φ(h) = 0. If f ∤ h,
  -- an inverse b with b·h ≡ 1 mod f gives 1 = Φ(b)·0 = 0 in K_g.
  Φ-inj-aux : ∀ x y → Dec (CF.Diff f (MQ.toP fd x) (MQ.toP fd y))
    → PK.eval (BC.mapP (MQ.toP fd x PF.+ₚ (PF.-ₚ_ (MQ.toP fd y)))) α ≡ TG.0K → x ≡ y
  Φ-inj-aux x y (yes d) _ = trans (sym (MQ.norm-toP fd x))
    (trans (MQ.norm-unique fd {p = MQ.toP fd x} {q = MQ.toP fd y} (record { difference = d })) (MQ.norm-toP fd y))
  Φ-inj-aux x y (no ¬d) h0 = ⊥-elim (TG.nontrivial chain)
    where
    chain : TG.1K ≡ TG.0K
    chain = trans (sym eval-const-one) (trans (sym (mod-eval (b PF.*ₚ (MQ.toP fd x PF.+ₚ (PF.-ₚ_ (MQ.toP fd y)))) (PF.const 𝟙) (CF._≈[_]_.difference binv)))
      (trans (PK.eval-cong α (BC.map-* b (MQ.toP fd x PF.+ₚ (PF.-ₚ_ (MQ.toP fd y)))))
        (trans (PK.eval-* (BC.mapP b) (BC.mapP (MQ.toP fd x PF.+ₚ (PF.-ₚ_ (MQ.toP fd y)))) α)
          (trans (cong (TG._*K_ (PK.eval (BC.mapP b) α)) h0) (mul-zeroʳ _)))))
      where
      bp = MF.field-inverse I ¬d
      b = proj₁ bp
      binv = proj₂ bp

  Φ-inj : ∀ x y → Φ x ≡ Φ y → x ≡ y
  Φ-inj x y h = Φ-inj-aux x y (MF.divides? f (MQ.toP fd x PF.+ₚ (PF.-ₚ_ (MQ.toP fd y))) fd) h0
    where
    h0 : PK.eval (BC.mapP (MQ.toP fd x PF.+ₚ (PF.-ₚ_ (MQ.toP fd y)))) α ≡ TG.0K
    h0 = trans (eval-sub (MQ.toP fd x) (MQ.toP fd y))
      (trans (cong (λ z → TG._+K_ z (TG.-K PK.eval (BC.mapP (MQ.toP fd y)) α)) h)
        (KR.-‿inverseʳ (PK.eval (BC.mapP (MQ.toP fd y)) α)))

  ----------------------------------------------------------------------
  -- The map on indices: Fin (qⁿ) → Fin (qⁿ) via the enumerations of K_f and K_g.

  dec : TF.K → TF.Elem
  dec = Inverse.to TF.enumerate

  enc-dec : ∀ i → TF.encode (dec i) ≡ i
  enc-dec i = Inverse.strictlyInverseʳ TF.enumerate i

  dec-enc : ∀ z → dec (TF.encode z) ≡ z
  dec-enc z = Inverse.strictlyInverseˡ TF.enumerate z

  Ψ : TF.K → TG.K
  Ψ i = Φ (dec i)

  Ψ-+ : ∀ i j → Ψ (i TF.+K j) ≡ Ψ i TG.+K Ψ j
  Ψ-+ i j = trans (cong Φ h2) (Φ-+ (dec i) (dec j))
    where
    h1 : i TF.+K j ≡ TF.encode (MQ._+ₖ_ fd (dec i) (dec j))
    h1 = trans (sym (cong₂ TF._+K_ (enc-dec i) (enc-dec j))) (sym (TF.encode-+ (dec i) (dec j)))
    h2 : dec (i TF.+K j) ≡ MQ._+ₖ_ fd (dec i) (dec j)
    h2 = trans (cong dec h1) (dec-enc _)

  Ψ-* : ∀ i j → Ψ (i TF.*K j) ≡ Ψ i TG.*K Ψ j
  Ψ-* i j = trans (cong Φ h2) (Φ-* (dec i) (dec j))
    where
    h1 : i TF.*K j ≡ TF.encode (MQ._*ₖ_ fd (dec i) (dec j))
    h1 = trans (sym (cong₂ TF._*K_ (enc-dec i) (enc-dec j))) (sym (TF.encode-* (dec i) (dec j)))
    h2 : dec (i TF.*K j) ≡ MQ._*ₖ_ fd (dec i) (dec j)
    h2 = trans (cong dec h1) (dec-enc _)

  Ψ-1 : Ψ TF.1K ≡ TG.1K
  Ψ-1 = trans (cong Φ h) Φ-1
    where
    h : dec TF.1K ≡ MQ.1ₖ fd
    h = trans (cong dec (sym TF.embed-one)) (dec-enc (MQ.1ₖ fd))

  Ψ-embed : ∀ a → Ψ (TF.embed a) ≡ TG.embed a
  Ψ-embed a = trans (cong Φ (dec-enc (MQ.norm fd (PF.const a)))) (Φ-embed a)

  Ψ-inj : ∀ {i j} → Ψ i ≡ Ψ j → i ≡ j
  Ψ-inj {i} {j} h = trans (sym (enc-dec i))
    (trans (cong TF.encode (Φ-inj (dec i) (dec j) h)) (enc-dec j))

  Ψ-surj : ∀ t → ∃ λ i → Ψ i ≡ t
  Ψ-surj t = inj-surj (q ℕ.^ suc e) Ψ Ψ-inj t

-- An isomorphism of F_q-algebras K_f → K_g.
record IsFieldIso (Ψ′ : TF.K → TG.K) : Set where
  field
    +-hom : ∀ i j → Ψ′ (i TF.+K j) ≡ Ψ′ i TG.+K Ψ′ j
    *-hom : ∀ i j → Ψ′ (i TF.*K j) ≡ Ψ′ i TG.*K Ψ′ j
    1-hom : Ψ′ TF.1K ≡ TG.1K
    embed-hom : ∀ a → Ψ′ (TF.embed a) ≡ TG.embed a
    injective : ∀ {i j} → Ψ′ i ≡ Ψ′ j → i ≡ j
    surjective : ∀ t → ∃ λ i → Ψ′ i ≡ t

iso-of : ∀ (α : TG.K) → PK.eval (BC.mapP f) α ≡ TG.0K → ∃ λ (Ψ′ : TF.K → TG.K) → IsFieldIso Ψ′
iso-of α root = Eval.Ψ α root , record
  { +-hom = Eval.Ψ-+ α root
  ; *-hom = Eval.Ψ-* α root
  ; 1-hom = Eval.Ψ-1 α root
  ; embed-hom = Eval.Ψ-embed α root
  ; injective = Eval.Ψ-inj α root
  ; surjective = Eval.Ψ-surj α root
  }

-- Uniqueness: for a root α of mapP f (`RIE.root-in-extension`, with m = 1), Ψ is an isomorphism K_f → K_g.
uniqueness : ∃ λ (Ψ′ : TF.K → TG.K) → IsFieldIso Ψ′
uniqueness = iso-of (proj₁ (RIE.root-in-extension 1 (sym (Data.Nat.Properties.*-identityˡ (ℕ.suc e))))) (proj₂ (RIE.root-in-extension 1 (sym (Data.Nat.Properties.*-identityˡ (ℕ.suc e)))))
