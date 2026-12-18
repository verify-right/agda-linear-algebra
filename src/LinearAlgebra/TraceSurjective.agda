{-# OPTIONS --safe --without-K #-}
-- The trace K → F is surjective and F-linear.
--
-- The trace polynomial Σ_{i<d} X^(q^i) has degree q^(d−1) < q^d = |K|, so it
-- does not vanish on all of K (`FrobeniusFixedField.roots-bound`). Its value
-- t = Tr x₀ ≠ 0 lies in F, and Tr (a·x₀) = a·t for a ∈ F. This does not
-- divide by d, so it holds when p ∣ d.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 2.23 (iii) (the trace is onto F).
open import Data.Nat.Base using (ℕ)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import LinearAlgebra.PrimeCharacteristic using (Characteristic)
module LinearAlgebra.TraceSurjective {q d Q : ℕ}
  (E : Extension q d Q) (C : Characteristic E) where

open import Data.Nat.Base using (zero; suc; _^_; _<_; _≤_; s≤s)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_; all?; ¬∀⟶∃¬)
open import Data.List.Base using (tabulate; length)
open import Data.List.Properties using (length-tabulate)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
import Data.Nat.Properties as ℕP
open Extension E
open import LinearAlgebra.FrobeniusTrace E C
open import LinearAlgebra.FrobeniusAdditive E C using (Φ)
open import LinearAlgebra.FrobeniusFixedField E
  using (two-elements; fixed-preimage; roots-bound)
open import LinearAlgebra.FrobeniusEmbedding E using (embedded-fixed)

private
  F-ring : CommutativeRing _ _
  F-ring = record { isCommutativeRing = field-F }
  module F = CommutativeRing F-ring
  module KR = CommutativeRing (record { isCommutativeRing = field-K })

  every : _
  every = tabulate {n = Q} (λ x → x)

  every-distinct = AllPairsP.tabulate⁺ {n = Q} {f = λ x → x} (λ {i} {j} i≢j → i≢j)

  -- a vanishing trace on all of K contradicts the degree bound
  not-all-zero : ∀ n → Q ≡ q ^ n → (∀ x → Tr n x ≡ zeroK) → ⊥
  not-all-zero zero e _ = absurd (subst (2 ≤_) e (two-elements oneK zeroK nontrivial-K))
    where
    absurd : 2 ≤ 1 → ⊥
    absurd (s≤s ())
  not-all-zero (suc n) e zeros = ℕP.<⇒≱ (subst (q ^ n <_) (sym e) (pow-< n))
    (subst (_≤ q ^ n) (length-tabulate (λ x → x))
      (roots-bound every (Tpoly-degree n) every-distinct
        (AllP.tabulate⁺ λ x → trans (eval-Tpoly (suc n) x) (zeros x))))

-- Some element has nonzero trace.
nonzero-trace : Σ (Fin Q) λ x → Tr d x ≢ zeroK
nonzero-trace with all? (λ x → Tr d x ≟ zeroK)
... | yes zeros = ⊥-elim (not-all-zero d card-K zeros)
... | no ¬zeros with ¬∀⟶∃¬ Q _ (λ x → Tr d x ≟ zeroK) ¬zeros
...   | x , nz = x , nz

-- The trace with values in F.
tr : Fin Q → Fin q
tr x = proj₁ (fixed-preimage (Tr d x) (Tr-fixed x))

embed-tr : ∀ x → embed (tr x) ≡ Tr d x
embed-tr x = proj₂ (fixed-preimage (Tr d x) (Tr-fixed x))

tr-add : ∀ x y → tr (x +K y) ≡ tr x +F tr y
tr-add x y = embed-injective (trans (embed-tr (x +K y))
  (trans (Tr-add d x y)
    (trans (cong₂ _+K_ (sym (embed-tr x)) (sym (embed-tr y)))
      (sym (embed-add (tr x) (tr y))))))

tr-scale : ∀ a x → tr (embed a *K x) ≡ a *F tr x
tr-scale a x = embed-injective (trans (embed-tr (embed a *K x))
  (trans (Tr-scale (embed a) (embedded-fixed a) d x)
    (trans (cong (embed a *K_) (sym (embed-tr x)))
      (sym (embed-mul a (tr x))))))

-- Surjectivity, with an explicit preimage.
tr-surjective : ∀ b → Σ (Fin Q) λ x → tr x ≡ b
tr-surjective b = embed (b *F t′) *K x₀ , proof
  where
  x₀ = proj₁ nonzero-trace
  t = tr x₀
  t≢0 : t ≢ zeroF
  t≢0 e = proj₂ nonzero-trace (trans (sym (embed-tr x₀)) (trans (cong embed e) embed-zero))
  t′ = proj₁ (inverse-F t t≢0)
  inv : t *F t′ ≡ oneF
  inv = proj₂ (inverse-F t t≢0)
  proof : tr (embed (b *F t′) *K x₀) ≡ b
  proof = trans (tr-scale (b *F t′) x₀)
    (trans (F.*-assoc b t′ t)
      (trans (cong (b *F_) (trans (F.*-comm t′ t) inv)) (F.*-identityʳ b)))
