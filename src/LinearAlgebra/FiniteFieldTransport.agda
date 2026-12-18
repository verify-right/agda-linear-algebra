{-# OPTIONS --safe --without-K #-}
-- Every finite field is a field on Fin q.
--
-- Given a field on a carrier A with a bijection A ↔ Fin q, the transported operations make Fin q a field and
-- `encode` preserves 0, 1, +, ·, −. The 𝔽_q developments stated on Fin q (rank, kernel counts, affine views, hiding
-- certificates) therefore apply to any finitely enumerated field. `fibre-cardinality`: the solutions of M·x = b over A,
-- encoded in Fin q, number q^nullity when one exists.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _^_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; _,_)
open import Function.Bundles using (_↔_; Inverse; _⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
module LinearAlgebra.FiniteFieldTransport {A : Set} {q : ℕ}
  {_+A_ _*A_ : A → A → A} { -A_ : A → A} {0A 1A : A}
  (isFieldA : IsCommutativeRing _≡_ _+A_ _*A_ -A_ 0A 1A)
  (inverseA : ∀ x → x ≢ 0A → ∃ λ y → x *A y ≡ 1A)
  (nontrivialA : 1A ≢ 0A)
  (finite : A ↔ Fin q) where

open Inverse finite using () renaming (to to encode; from to decode; strictlyInverseˡ to encode-decode; strictlyInverseʳ to decode-encode)
open IsCommutativeRing isFieldA using (+-assoc; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ; +-comm; *-assoc; *-identityˡ; *-identityʳ; distribˡ; distribʳ; *-comm)

_⊕_ _⊗_ : Fin q → Fin q → Fin q
x ⊕ y = encode (decode x +A decode y)
x ⊗ y = encode (decode x *A decode y)

⊖_ : Fin q → Fin q
⊖ x = encode (-A decode x)

𝟘 𝟙 : Fin q
𝟘 = encode 0A
𝟙 = encode 1A

encode-+ : ∀ x y → encode (x +A y) ≡ encode x ⊕ encode y
encode-+ x y = cong encode (sym (cong₂ _+A_ (decode-encode x) (decode-encode y)))

encode-* : ∀ x y → encode (x *A y) ≡ encode x ⊗ encode y
encode-* x y = cong encode (sym (cong₂ _*A_ (decode-encode x) (decode-encode y)))

private
  -- decode of an encoded value.
  d : ∀ a → decode (encode a) ≡ a
  d = decode-encode

  back : ∀ x → encode (decode x) ≡ x
  back = encode-decode

isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙
isField = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = Relation.Binary.PropositionalEquality.isEquivalence ; ∙-cong = cong₂ _⊕_ }
            ; assoc = λ x y z → cong encode (trans (cong (_+A decode z) (d _)) (trans (+-assoc _ _ _) (cong (decode x +A_) (sym (d _))))) }
          ; identity = (λ x → trans (cong (λ a → encode (a +A decode x)) (d 0A)) (trans (cong encode (+-identityˡ _)) (back x)))
                     , (λ x → trans (cong (λ a → encode (decode x +A a)) (d 0A)) (trans (cong encode (+-identityʳ _)) (back x))) }
        ; inverse = (λ x → cong encode (trans (cong (_+A decode x) (d _)) (-‿inverseˡ _)))
                  , (λ x → cong encode (trans (cong (decode x +A_) (d _)) (-‿inverseʳ _)))
        ; ⁻¹-cong = cong ⊖_ }
      ; comm = λ x y → cong encode (+-comm _ _) }
    ; *-cong = cong₂ _⊗_
    ; *-assoc = λ x y z → cong encode (trans (cong (_*A decode z) (d _)) (trans (*-assoc _ _ _) (cong (decode x *A_) (sym (d _)))))
    ; *-identity = (λ x → trans (cong (λ a → encode (a *A decode x)) (d 1A)) (trans (cong encode (*-identityˡ _)) (back x)))
                 , (λ x → trans (cong (λ a → encode (decode x *A a)) (d 1A)) (trans (cong encode (*-identityʳ _)) (back x)))
    ; distrib = (λ x y z → cong encode (trans (cong (decode x *A_) (d _)) (trans (distribˡ _ _ _) (sym (cong₂ _+A_ (d _) (d _))))))
              , (λ x y z → cong encode (trans (cong (_*A decode x) (d _)) (trans (distribʳ _ _ _) (sym (cong₂ _+A_ (d _) (d _)))))) }
  ; *-comm = λ x y → cong encode (*-comm _ _) }

nontrivial : 𝟙 ≢ 𝟘
nontrivial e = nontrivialA (trans (sym (d 1A)) (trans (cong decode e) (d 0A)))

inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙
inverse x x≢0 with inverseA (decode x) (λ e → x≢0 (trans (sym (back x)) (cong encode e)))
... | y , e = encode y , cong encode (trans (cong (decode x *A_) (d y)) e)

open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; dot; module Solve)
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution)
open import LinearAlgebra.SolutionCount isField inverse nontrivial using (solution?; solution-count)
open import Counting.FunctionCount using (countF)

dotA : ∀ {n} → (Fin n → A) → (Fin n → A) → A
dotA {zero} r x = 0A
dotA {suc n} r x = (r zero *A x zero) +A dotA (λ j → r (suc j)) (λ j → x (suc j))

encode-dot : ∀ {n} (r x : Fin n → A) → dot (λ j → encode (r j)) (λ j → encode (x j)) ≡ encode (dotA r x)
encode-dot {zero} r x = refl
encode-dot {suc n} r x = trans (cong₂ _⊕_ (sym (encode-* (r zero) (x zero))) (encode-dot (λ j → r (suc j)) (λ j → x (suc j))))
  (sym (encode-+ _ _))

module _ {m n} (M : Fin m → Fin n → A) (b : Fin m → A) where

  M′ : Matrix m n
  M′ i j = encode (M i j)

  b′ : Row m
  b′ i = encode (b i)

  -- x solves over A iff its encoding solves over Fin q.
  solutions : ∀ (x : Fin n → A) → (∀ i → dotA (M i) x ≡ b i) ⇔ Solution M′ b′ (λ j → encode (x j))
  solutions x = mk⇔
    (λ s i → trans (encode-dot (M i) x) (cong encode (s i)))
    (λ s i → trans (sym (d _)) (trans (cong decode (trans (sym (encode-dot (M i) x)) (s i))) (d _)))

  fibre-cardinality : ∀ x₀ → (∀ i → dotA (M i) x₀ ≡ b i) → countF (solution? M′ b′) ≡ q ^ Solve.nullity M′
  fibre-cardinality x₀ s = solution-count M′ b′ (λ j → encode (x₀ j)) (Equivalence.to (solutions x₀) s)
