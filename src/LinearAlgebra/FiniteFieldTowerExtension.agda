{-# OPTIONS --safe --without-K #-}
-- The tower F_{qⁿ} = F_q[X]/(f) as an `Extension q n (qⁿ)`, and the
-- Frobenius x ↦ x^q as a ring endomorphism fixing F_q.
--
--   * `extension`: the record of `LinearAlgebra.EffectiveFiniteExtension`.
--     The coordinates of x are the coefficients of its representative of
--     degree < n, so 1, X, …, X^(n−1) is the basis.
--   * `characteristic`: if F_q has characteristic p (p prime, q = p^k,
--     p·1 = 0 in F_q), so has F_{qⁿ}, since `embed` is additive.
--   * `frob-+`, `frob-*`, `frob-embed`: x ↦ x^q preserves + and · and fixes
--     F_q. Additivity is `LinearAlgebra.FrobeniusAdditive.add-pⁿ` at
--     p^k = q.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 1.46 ((a + b)^q = a^q + b^q in characteristic p, q = p^k)
--   and Theorem 1.86 (F[X]/(f) has basis 1, X, …, X^(n−1)).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FiniteFieldTowerExtension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (zero; _^_)
open import Data.Nat.Primality using (Prime)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; lookup; toList)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Mult using () renaming (_×_ to mult)
import Algebra.Polynomial.MonogenicQuotient
import Algebra.Polynomial.Base
open import LinearAlgebra.FiniteFieldTower isFieldF inverseF 1≢0F
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
import LinearAlgebra.PrimeCharacteristic as PC
open import LinearAlgebra.FiniteFieldTowerPowers using (module Powers)

private
  module PF = Algebra.Polynomial.Base isFieldF
  open PF using (Poly; _+ₚ_; _·_; _*ₚ_; const)

  -- Coefficient lists of tabulated vectors.
  toList-+ : ∀ {k} (u v : Fin k → Fin q) →
    toList (tabulate (λ i → u i ⊕ v i)) ≡ toList (tabulate u) +ₚ toList (tabulate v)
  toList-+ {zero}  u v = refl
  toList-+ {suc k} u v = cong (u F.zero ⊕ v F.zero ∷_) (toList-+ (λ i → u (F.suc i)) (λ i → v (F.suc i)))
    where open import Data.List.Base using (_∷_)

  toList-· : ∀ {k} a (v : Fin k → Fin q) →
    toList (tabulate (λ i → a ⊗ v i)) ≡ a · toList (tabulate v)
  toList-· {zero}  a v = refl
  toList-· {suc k} a v = cong (a ⊗ v F.zero ∷_) (toList-· a (λ i → v (F.suc i)))
    where open import Data.List.Base using (_∷_)

module TowerExtension (f : List (Fin q)) (e : ℕ) (I : Irreducible f e) where

  open Tower f e I
  open Irreducible I using (f-degree)
  private
    module MQ = Algebra.Polynomial.MonogenicQuotient isFieldF _≟_ inverseF f {n}
  open MQ using (norm; toP; norm-correct; norm-unique; norm-toP; _+ₖ_; _*ₖ_)
  open import Algebra.Polynomial.Congruence isFieldF using (≈⇒≈[]; mod-trans; mod-*; mod-refl)
  open import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF using (const-*)

  decode : K → Elem
  decode = Inverse.to enumerate

  -- Coordinates in the basis 1, X, …, X^(n−1).
  coordinates : K → Fin n → Fin q
  coordinates x = lookup (decode x)

  expand : (Fin n → Fin q) → K
  expand v = encode (tabulate v)

  basis : Fin n → K
  basis i = expand λ j → if does (i ≟ j) then 𝟙 else 𝟘

  expand-coordinates : ∀ x → expand (coordinates x) ≡ x
  expand-coordinates x = trans (cong encode (tabulate∘lookup (decode x))) (Inverse.strictlyInverseʳ enumerate x)

  coordinates-expand : ∀ v i → coordinates (expand v) i ≡ v i
  coordinates-expand v i = trans (cong (λ w → lookup w i) (Inverse.strictlyInverseˡ enumerate (tabulate v))) (lookup∘tabulate v i)

  coordinates-injective : ∀ {x y} → (∀ i → coordinates x i ≡ coordinates y i) → x ≡ y
  coordinates-injective {x} {y} c = trans (sym (expand-coordinates x)) (trans (cong encode (tabulate-cong c)) (expand-coordinates y))

  expand-add : ∀ u v → expand (λ i → u i ⊕ v i) ≡ expand u +K expand v
  expand-add u v = trans (cong encode (sym (trans (cong (norm f-degree) (sym (toList-+ u v))) (norm-toP f-degree _))))
    (encode-+ (tabulate u) (tabulate v))

  expand-scale : ∀ a v → expand (λ i → a ⊗ v i) ≡ embed a *K expand v
  expand-scale a v = trans (cong encode (sym (trans (norm-unique f-degree
      (mod-trans (mod-* (norm-correct f-degree (const a)) (mod-refl {f} {toP f-degree (tabulate v)}))
        (≈⇒≈[] (PF.≈-trans (const-* a (toList (tabulate v)))
          (subst (PF._≈ₚ (toList (tabulate (λ i → a ⊗ v i)))) (toList-· a v) PF.≈-refl)))))
      (norm-toP f-degree _))))
    (encode-* (embedA a) (tabulate v))

  extension : Extension q n (q ^ n)
  extension = record
    { card-K = refl
    ; field-F = isFieldF ; inverse-F = inverseF ; nontrivial-F = 1≢0F
    ; field-K = isField ; inverse-K = inverse ; nontrivial-K = nontrivial
    ; embed = embed ; embed-injective = embed-injective ; embed-zero = embed-zero
    ; embed-one = embed-one ; embed-add = embed-add ; embed-mul = embed-mul
    ; basis = basis ; coordinates = coordinates ; expand = expand
    ; expand-coordinates = expand-coordinates ; coordinates-expand = coordinates-expand
    ; coordinates-injective = coordinates-injective
    ; expand-add = expand-add ; expand-scale = expand-scale
    ; basis-coordinate = λ i j → coordinates-expand (λ j′ → if does (i ≟ j′) then 𝟙 else 𝟘) j
    }

  ------------------------------------------------------------------------
  -- Characteristic and the Frobenius endomorphism.

  private
    F-ring K-ring : CommutativeRing _ _
    F-ring = record { isCommutativeRing = isFieldF }
    K-ring = record { isCommutativeRing = isField }

  -- m · a = a + ⋯ + a in F_q and in F_{qⁿ}.
  multF = mult (CommutativeRing.semiring F-ring)
  multK = mult (CommutativeRing.semiring K-ring)

  embed-mult : ∀ m a → embed (multF m a) ≡ multK m (embed a)
  embed-mult zero    a = embed-zero
  embed-mult (suc m) a = trans (embed-add a (multF m a)) (cong (embed a +K_) (embed-mult m a))

  open Powers isField using (pow≡^)

  module Frobenius (p k : ℕ) (prime : Prime p) (card-F : q ≡ p ^ k)
    (char-F : multF p 𝟙 ≡ 𝟘) where

    characteristic : PC.Characteristic extension
    characteristic = record
      { p = p ; k = k ; prime = prime ; card-F = card-F
      ; char = trans (sym (embed-mult p 𝟙)) (trans (cong embed char-F) embed-zero) }

    open import LinearAlgebra.FrobeniusAdditive extension characteristic using (add-pⁿ)
    open import Algebra.Properties.CommutativeSemiring.Exp (CommutativeRing.commutativeSemiring K-ring) using (^-distrib-*)

    frob-+ : ∀ x y → frob (x +K y) ≡ frob x +K frob y
    frob-+ x y = subst (λ m → pow m (x +K y) ≡ pow m x +K pow m y) (sym card-F)
      (trans (pow≡^ (p ^ k) (x +K y)) (trans (add-pⁿ k x y)
        (sym (cong₂ _+K_ (pow≡^ (p ^ k) x) (pow≡^ (p ^ k) y)))))

    frob-* : ∀ x y → frob (x *K y) ≡ frob x *K frob y
    frob-* x y = trans (pow≡^ q (x *K y)) (trans (^-distrib-* x y q)
      (sym (cong₂ _*K_ (pow≡^ q x) (pow≡^ q y))))

    frob-embed : ∀ a → frob (embed a) ≡ embed a
    frob-embed = embed-fixed
