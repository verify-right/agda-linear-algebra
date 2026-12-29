{-# OPTIONS --safe --without-K #-}
-- Unconditional local rank preservation for the kernel of an explicit matrix H over a discrete
-- field: for c with at most k+1 nonzero entries,  H c = 0  ⇔  c ∈ W_{≤k}, the span of the
-- circuits of ker H of support ≤ k+1.  The decidability hypothesis `smaller?` of
-- `CircuitDecomposition` is proved from `KernelCircuits.nonzero-kernel?` applied to H stacked
-- with the unit rows e_k for k ∉ supp c and k = i, for each i ∈ supp c.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_; proj₂)
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (map′; dec-true; _×?_; ¬?)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
module LinearAlgebra.KernelCircuitsLocal {F : Set}
  {_⊕_ _⊗_ : F → F → F} {⊖_ : F → F} {𝟘 𝟙 : F}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : Decidable {A = F} _≡_)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (any?) renaming (_≟_ to _≟ᶠ_)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.KernelCircuits isField _≟_ inverse nontrivial
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; 0#; zeroʳ; +-identityˡ)
import LinearAlgebra.CircuitDecomposition as CD

private
  does⇒ : ∀ {A : Set} (a? : Dec A) → does a? ≡ true → A
  does⇒ (yes a) _ = a
  does⇒ (no _) ()

  ∨-split : ∀ p q → p ∨ q ≡ true → p ≡ true ⊎ q ≡ true
  ∨-split true q _ = inj₁ refl
  ∨-split false q e = inj₂ e

module _ {m n} (H : Matrix m n) where

  Rel : Row n → Set
  Rel = Kernel H

  L0 : Rel (λ _ → 0#)
  L0 i = dot-zeroʳ (H i) _ (λ _ → refl)

  L+ : ∀ {c d} → Rel c → Rel d → Rel (λ i → c i + d i)
  L+ {c} {d} rc rd i = trans (dot-+ʳ (H i) c d) (trans (cong₂′ (rc i) (rd i)) (+-identityˡ 0#))
    where cong₂′ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
          cong₂′ refl refl = refl

  L* : ∀ a {c} → Rel c → Rel (λ i → a * c i)
  L* a {c} rc i = trans (dot-scaleʳ a (H i) c) (trans (cong (a *_) (rc i)) (zeroʳ a))

  Lresp : ∀ {c d} → (∀ i → c i ≡ d i) → Rel c → Rel d
  Lresp e rc i = trans (sym (dot-cong (H i) e)) (rc i)

  module C = CD isField _≟_ inverse Rel L0 L+ L* Lresp

  -- coordinates forced to vanish: those outside supp c, and i
  forced : Row n → Fin n → Fin n → Bool
  forced c i k = does (c k ≟ 0#) ∨ does (k ≟ᶠ i)

  witness-iff : ∀ c i → c i ≢ 0# →
    (∃ λ x → Kernel (stack H (forced c i)) x × ¬ Zero x) →
    ∃ λ d → Rel d × ¬ C.Zero d × C.SuppIn d c × d i ≡ 0#
  witness-iff c i ci (x , K , nz) with kernel-stack H (forced c i) x
  ... | fwd , _ with fwd K
  ... | KH , KB = x , KH , nz , (λ k ck → KB k (∨-true-l (dec-true (c k ≟ 0#) ck))) , KB i (∨-true-r (dec-true (i ≟ᶠ i) refl))
    where ∨-true-l : ∀ {p q} → p ≡ true → p ∨ q ≡ true
          ∨-true-l refl = refl
          ∨-true-r : ∀ {p q} → q ≡ true → p ∨ q ≡ true
          ∨-true-r {true} _ = refl
          ∨-true-r {false} e = e

  witness-back : ∀ c i →
    (∃ λ d → Rel d × ¬ C.Zero d × C.SuppIn d c × d i ≡ 0#) →
    ∃ λ x → Kernel (stack H (forced c i)) x × ¬ Zero x
  witness-back c i (d , KH , nz , sub , di) = d , bwd , nz
    where
    KB : ∀ k → forced c i k ≡ true → d k ≡ 0#
    KB k e with ∨-split _ _ e
    ... | inj₁ p = sub k (does⇒ (c k ≟ 0#) p)
    ... | inj₂ q = subst (λ t → d t ≡ 0#) (sym (does⇒ (k ≟ᶠ i) q)) di
    bwd : Kernel (stack H (forced c i)) d
    bwd = proj₂ (kernel-stack H (forced c i) d) (KH , KB)

  smaller? : ∀ c → Rel c → Dec (C.Smaller c)
  smaller? c _ = map′ to from (any? P?)
    where
    P : Fin n → Set
    P i = c i ≢ 0# × (∃ λ x → Kernel (stack H (forced c i)) x × ¬ Zero x)
    P? : ∀ i → Dec (P i)
    P? i = ¬? (c i ≟ 0#) ×? nonzero-kernel? (stack H (forced c i))
    to : ∃ P → C.Smaller c
    to (i , ci , w) with witness-iff c i ci w
    ... | d , KH , nz , sub , di = d , KH , nz , sub , i , ci , di
    from : C.Smaller c → ∃ P
    from (d , KH , nz , sub , i , ci , di) = i , ci , witness-back c i (d , KH , nz , sub , di)

  -- local rank preservation, unconditional
  kernel-local : ∀ {k c} → C.nnz smaller? c ≤ suc k →
    (Rel c → C.W smaller? k c) × (C.W smaller? k c → Rel c)
  kernel-local = C.local-kernel smaller?
