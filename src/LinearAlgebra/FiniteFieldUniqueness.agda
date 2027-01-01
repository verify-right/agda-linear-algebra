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
import LinearAlgebra.FiniteFieldEmbedding isFieldF inverseF 1≢0F f e I g e J as FE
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
-- Counting in K_g: an injective self-map of a finite field is surjective.

------------------------------------------------------------------------
-- The evaluation at a root α of mapP f.

module Eval (α : TG.K) (root : PK.eval (BC.mapP f) α ≡ TG.0K) where
  open FE.Eval α root public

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
