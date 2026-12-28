{-# OPTIONS --safe --without-K #-}

-- Decompositions into r pure tensors, that is, rank ≤ r: they pass to
-- restrictions (`exact-restricts`), multiply for the Kronecker product
-- (`exact-kron`), and are preserved by homomorphisms of the coefficients
-- (`exact-map`).
open import Algebra.Bundles using (CommutativeSemiring)

module Tensor.Rank {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Tensor.Decomposition R
open import Tensor.Finite R
open import Tensor.Legwise using (Zip; module Ops)
open import Tensor.Restriction R
open Ops R using (kron; pair; product-law)

exact-restricts : ∀ {ds es r} {S : Tensor ds} {T : Tensor es} → Restricts S T → Exact S r → Exact T r
exact-restricts (restricts As p) (exact f q) = exact (λ m → transform As (f m)) λ i →
  trans (act-law As f i) (trans (act-cong {As = As} ≋ᵐ-refl q i) (p i))

exact-kron : ∀ {ds es fs r s} {S : Tensor ds} {T : Tensor es} (z : Zip ℕ._*_ ds es fs) →
  Exact S r → Exact T s → Exact (kron z S T) (r ℕ.* s)
exact-kron z (exact f p) (exact g q) = exact (flatten λ i j → pair z (f i) (g j)) λ x →
  trans (product-law z f g x) (*-cong (p _) (q _))

module _ {c′ ℓ′} (R′ : CommutativeSemiring c′ ℓ′) where
  private
    module R′ = CommutativeSemiring R′
    import Tensor.Decomposition R′ as D
    import Tensor.Finite R′ as T

  module _ (h : R′.Carrier → Carrier) (h-cong : ∀ {x y} → x R′.≈ y → h x ≈ h y) (h-0 : h R′.0# ≈ 0#) (h-1 : h R′.1# ≈ 1#)
      (h-+ : ∀ x y → h (x R′.+ y) ≈ h x + h y) (h-* : ∀ x y → h (x R′.* y) ≈ h x * h y) where
    open import Tensor.Naturality R′ R using (sum-map)

    private
      pure-map : ∀ {ds} → D.Pure ds → Pure ds
      pure-map D.[]       = []
      pure-map (u D.∷ us) = (λ i → h (u i)) ∷ pure-map us

      value-map : ∀ {ds} (p : D.Pure ds) → value (pure-map p) ≈ᵗ λ i → h (D.value p i)
      value-map D.[]       tt       = sym h-1
      value-map (u D.∷ us) (i , is) = trans (*-cong refl (value-map us is)) (sym (h-* _ _))

    exact-map : ∀ {ds r} {T : T.Tensor ds} → D.Exact T r → Exact (λ i → h (T i)) r
    exact-map {r = r} (D.exact f p) = exact (λ m → pure-map (f m)) λ i → trans (sum-cong-≋ {r} λ m → value-map (f m) i)
      (trans (sym (sum-map h h-cong h-0 h-+ h-* {r} (λ m → D.value (f m) i))) (h-cong (p i)))
