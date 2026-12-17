{-# OPTIONS --safe --without-K #-}
-- Canonical forms omit zero rows and use the rightmost pivot convention.
-- A unital field endomorphism suffices, even for one-sided stability.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.ReducedEchelon.Transport {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to z; suc to s)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Vec.Base using (map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality using (refl; trans; sym; cong; cong₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import LinearAlgebra.ReducedEchelon isField nontrivial
open import LinearAlgebra.ReducedEchelon.Existence isField nontrivial _≟_ inverse
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring)
  using (sum; sum-cong-≋)

private
  variable n k d : ℕ

basis : (M : Fin d → Fin n → A) → Fin (proj₁ (form M)) → Fin n → A
basis M = row (proj₂ (form M))

module Action (σ : A → A) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b) where

  act : (Fin d → Fin n → A) → Fin d → Fin n → A
  act M i j = σ (M i j)

  transform : RREF n k → RREF n k
  transform [] = []
  transform (pivot E) = pivot (transform E)
  transform (free v E) = free (map σ v) (transform E)

  entries : (E : RREF n k) → ∀ i j → row (transform E) i j ≡ σ (row E i j)
  entries (pivot E) z z = sym σ1
  entries (pivot E) z (s j) = sym σ0
  entries (pivot E) (s i) z = sym σ0
  entries (pivot E) (s i) (s j) = entries E i j
  entries (free v E) i z = lookup-map i σ v
  entries (free v E) i (s j) = entries E i j

  private
    sums : (v : Fin k → A) → σ (sum v) ≡ sum (λ i → σ (v i))
    sums {zero} v = σ0
    sums {suc k} v = trans (add (v z) _) (cong (σ (v z) ⊕_) (sums (λ i → v (s i))))

    transport : {M : Fin d → Fin n → A} {N : Fin d → Fin n → A} →
      (∀ i j → N i j ≡ σ (M i j)) → ∀ {x y} → (∀ j → y j ≡ σ (x j)) →
      InSpan M x → InSpan N y
    transport {M = M} e h (c , eq) = (λ i → σ (c i)) , λ j →
      trans (h j) (trans (cong σ (eq j)) (trans (sums (λ i → c i ⊗ M i j))
        (sum-cong-≋ (λ i → trans (mul (c i) (M i j)) (cong (σ (c i) ⊗_) (sym (e i j)))))))

  equivariant : (M : Fin d → Fin n → A) →
    form (act M) ≡ (proj₁ (form M) , transform (proj₂ (form M)))
  equivariant M = unique F (transform E)
    (λ i → compose (out′ i) (λ l → transport (entries E) (λ j → refl) (into l)))
    (λ i → compose (transport (λ a b → refl) (entries E i) (out i)) into′)
    where
    E = proj₂ (form M)
    F = proj₂ (form (act M))
    into = proj₁ (proj₂ (proj₂ (reduce M)))
    out = proj₂ (proj₂ (proj₂ (reduce M)))
    into′ = proj₁ (proj₂ (proj₂ (reduce (act M))))
    out′ = proj₂ (proj₂ (proj₂ (reduce (act M))))

  Stable : (Fin d → Fin n → A) → Set
  Stable M = ∀ i → InSpan M (act M i)

  Fixed : (Fin d → Fin n → A) → Set
  Fixed M = ∀ i j → σ (basis M i j) ≡ basis M i j

  private
    pivots-fixed : (E : RREF n k) → ∀ i l →
      σ (row E i (pivot-column E l)) ≡ row E i (pivot-column E l)
    pivots-fixed (pivot E) z z = σ1
    pivots-fixed (pivot E) (s i) z = σ0
    pivots-fixed (pivot E) z (s l) = σ0
    pivots-fixed (pivot E) (s i) (s l) = pivots-fixed E i l
    pivots-fixed (free v E) i l = pivots-fixed E i l

    rigid : (E : RREF n k) → ∀ i → Spans E (act (row E) i) →
      ∀ j → σ (row E i j) ≡ row E i j
    rigid E i (c , eq) j = trans (eq j)
      (trans (sum-cong-≋ (λ l → cong (_⊗ row E l j) (coeff l)))
        (unit E i (λ l → row E l j)))
      where
      coeff : ∀ l → c l ≡ row E i (pivot-column E l)
      coeff l = trans (sym (at-pivot E c l))
        (trans (sym (eq (pivot-column E l))) (pivots-fixed E i l))

  criterion : (M : Fin d → Fin n → A) → Stable M ⇔ Fixed M
  criterion M = mk⇔
    (λ h i → rigid E i (compose (compose (transport (λ a b → refl) (λ j → refl) (out i)) h) into))
    (λ h i → compose (transport (λ a b → sym (h a b)) (λ j → refl) (into i)) out)
    where
    E = proj₂ (form M)
    into = proj₁ (proj₂ (proj₂ (reduce M)))
    out = proj₂ (proj₂ (proj₂ (reduce M)))
