{-# OPTIONS --safe --without-K #-}
-- Equality certificates for kernel presentations of subspaces and linear relations.
--
-- H₁ : a × d and H₂ : b × d present the subspaces ker H₁, ker H₂ of Fᵈ (with d = m + n: relations Fᵐ ⇸ Fⁿ).
--   * `Equal`: factorizations H₂ = G·H₁ and H₁ = G′·H₂;
--   * `sound`, `complete`: a certificate exists iff the kernels are equal;
--   * `decide`: a certificate, or a vector in exactly one of the two kernels;
--   * `same-form`, `from-form`: kernels are equal iff the reduced echelon forms are (`ReducedEchelon.Existence`).
-- The factorization criterion is `LinearAlgebra.Factorization`; nothing here eliminates again.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.PresentationEquality {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Relation.Nullary using (¬_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; dot)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor; factor-kernel; alternative)
open import LinearAlgebra.ReducedEchelon.Existence isField nontrivial _≟_ inverse using (form; canonical; reduce; compose; InSpan)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (RREF; row; Spans)
open import Relation.Binary.PropositionalEquality using (refl; sym)

module _ {a b d} (H₁ : Matrix a d) (H₂ : Matrix b d) where

  record Equal : Set where
    field
      forth : Factors H₂ H₁
      back  : Factors H₁ H₂

  sound : Equal → (∀ v → Kernel H₁ v → Kernel H₂ v) × (∀ v → Kernel H₂ v → Kernel H₁ v)
  sound e = factor-kernel H₁ H₂ (Equal.forth e) , factor-kernel H₂ H₁ (Equal.back e)

  complete : (∀ v → Kernel H₁ v → Kernel H₂ v) → (∀ v → Kernel H₂ v → Kernel H₁ v) → Equal
  complete f g = record { forth = factor H₁ H₂ f ; back = factor H₂ H₁ g }

  -- Equal kernels give the same reduced echelon form of the rows.
  same-form : Equal → form H₁ ≡ form H₂
  same-form e = canonical H₁ H₂
    (λ r → proj₁ (Equal.back e) r , proj₂ (Equal.back e) r)
    (λ t → proj₁ (Equal.forth e) t , proj₂ (Equal.forth e) t)

-- Either ker S ⊆ ker G, or a vector of ker S outside ker G.
inclusion : ∀ {a b d} (S : Matrix a d) (G : Matrix b d) →
  Factors G S ⊎ (Σ _ λ v → Kernel S v × ¬ Kernel G v)
inclusion {a} {b} {d} S G with search b G
  where
  search : ∀ b (G : Matrix b d) → Factors G S ⊎ (Σ _ λ v → Kernel S v × ¬ Kernel G v)
  search ℕ.zero G = inj₁ ((λ ()) , (λ ()))
  search (ℕ.suc b) G with alternative S (G Fin.zero) | search b (λ i → G (Fin.suc i))
  ... | inj₂ (v , k , sep) | _ = inj₂ (v , k , λ kg → sep (kg Fin.zero))
  ... | inj₁ _ | inj₂ (v , k , sep) = inj₂ (v , k , λ kg → sep (λ i → kg (Fin.suc i)))
  ... | inj₁ (F , e) | inj₁ (Fs , es) = inj₁ ((λ { Fin.zero → F ; (Fin.suc i) → Fs i }) , (λ { Fin.zero → e ; (Fin.suc i) → es i }))
... | r = r

decide : ∀ {a b d} (H₁ : Matrix a d) (H₂ : Matrix b d) →
  Equal H₁ H₂ ⊎ ((Σ _ λ v → Kernel H₁ v × ¬ Kernel H₂ v) ⊎ (Σ _ λ v → Kernel H₂ v × ¬ Kernel H₁ v))
decide H₁ H₂ with inclusion H₁ H₂ | inclusion H₂ H₁
... | inj₂ w | _ = inj₂ (inj₁ w)
... | inj₁ _ | inj₂ w = inj₂ (inj₂ w)
... | inj₁ f | inj₁ g = inj₁ (record { forth = f ; back = g })

-- Converse: equal reduced echelon forms give a certificate.
private
  transfer : ∀ {n d e} {rs : Fin d → Fin n → A} {ts : Fin e → Fin n → A} (p p′ : Σ ℕ (RREF n)) → p ≡ p′ →
    (∀ r → Spans (proj₂ p) (rs r)) → (∀ i → InSpan ts (row (proj₂ p′) i)) → ∀ r → InSpan ts (rs r)
  transfer p .p refl down up r = compose (down r) up

  rows-in : ∀ {n d e} (rs : Fin d → Fin n → A) (ts : Fin e → Fin n → A) → form rs ≡ form ts → ∀ r → InSpan ts (rs r)
  rows-in rs ts eq = transfer (form rs) (form ts) eq (proj₁ (proj₂ (proj₂ (reduce rs)))) (proj₂ (proj₂ (proj₂ (reduce ts))))

from-form : ∀ {a b d} (H₁ : Matrix a d) (H₂ : Matrix b d) → form H₁ ≡ form H₂ → Equal H₁ H₂
from-form H₁ H₂ eq = record
  { forth = (λ r → proj₁ (rows-in H₂ H₁ (sym eq) r)) , λ r → proj₂ (rows-in H₂ H₁ (sym eq) r)
  ; back = (λ r → proj₁ (rows-in H₁ H₂ eq r)) , λ r → proj₂ (rows-in H₁ H₂ eq r) }
