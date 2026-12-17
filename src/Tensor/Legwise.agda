{-# OPTIONS --safe --without-K #-}
module Tensor.Legwise where

open import Algebra.Bundles using (CommutativeSemiring)
open import Tensor.Index
open import Data.Nat.Base using (ℕ; suc; zero; _^_) renaming (_*_ to _×ₙ_; _+_ to _+ₙ_)
open import Data.List.Base using ([]; _∷_; map)
open import Data.Fin.Base using (Fin; remQuot; splitAt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Tensor.Finite
import Tensor.Decomposition
import Matrix.Kronecker

data Zip (op : ℕ → ℕ → ℕ) : Shape → Shape → Shape → Set where
  end : Zip op [] [] []
  leg : ∀ {d e ds es fs} → Zip op ds es fs → Zip op (d ∷ ds) (e ∷ es) (op d e ∷ fs)

power-step : ∀ ds k → Zip _×ₙ_ ds (map (_^ k) ds) (map (_^ suc k) ds)
power-step [] k = end
power-step (d ∷ ds) k = leg (power-step ds k)

unpair : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Index fs → Index ds × Index es
unpair end tt = tt , tt
unpair (leg {e = e} z) (i , is) =
  let j , k = remQuot e i
      js , ks = unpair z is
  in (j , js) , (k , ks)

module Ops {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R hiding (zero)
  open Tensor.Finite R
  open Tensor.Decomposition R
  open Matrix.Kronecker R using (sum-product)

  kron : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Tensor ds → Tensor es → Tensor fs
  kron z T U i = T (proj₁ (unpair z i)) * U (proj₂ (unpair z i))

  pair : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Pure ds → Pure es → Pure fs
  pair end [] [] = []
  pair (leg {d} {e} z) (u ∷ us) (v ∷ vs) =
    (λ i → u (proj₁ (remQuot {d} e i)) * v (proj₂ (remQuot {d} e i))) ∷ pair z us vs

  private
    swap : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
    swap a b c d = trans (*-assoc a b _)
      (trans (*-cong refl (trans (sym (*-assoc b c d))
        (trans (*-cong (*-comm b c) refl) (*-assoc c b d)))) (sym (*-assoc a c _)))

  pair-law : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (u : Pure ds) (v : Pure es) →
    value (pair z u v) ≈ᵗ kron z (value u) (value v)
  pair-law end [] [] tt = sym (*-identityˡ _)
  pair-law (leg z) (u ∷ us) (v ∷ vs) (i , is) =
    trans (*-cong refl (pair-law z us vs is)) (swap _ _ _ _)

  product-law : ∀ {ds es fs r s} (z : Zip _×ₙ_ ds es fs) (f : Fin r → Pure ds) (g : Fin s → Pure es) →
    eval (flatten (λ i j → pair z (f i) (g j))) ≈ᵗ kron z (eval f) (eval g)
  product-law z f g x = trans (flatten-law (λ i j → pair z (f i) (g j)) x)
    (trans (sum-cong-≋ λ i → sum-cong-≋ λ j → pair-law z (f i) (g j) x)
      (sym (sum-product (λ i → value (f i) (proj₁ (unpair z x)))
        (λ j → value (g j) (proj₂ (unpair z x))))))

  -- Injections into disjoint coordinate blocks on every leg.
  left : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Maps fs ds
  left end = []
  left (leg {d} z) = (λ i → row (splitAt d i)) ∷ left z
    where
    row : ∀ {e} → Data.Sum.Base._⊎_ (Fin d) (Fin e) → Fin d → Carrier
    row (inj₁ i) = I i
    row (inj₂ _) _ = 0#

  right : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Maps fs es
  right end = []
  right (leg {d} {e} z) = (λ i → row (splitAt d i)) ∷ right z
    where
    row : Data.Sum.Base._⊎_ (Fin d) (Fin e) → Fin e → Carrier
    row (inj₁ _) _ = 0#
    row (inj₂ i) = I i

  direct : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Tensor ds → Tensor es → Tensor fs
  direct z T U x = act (left z) T x + act (right z) U x

  power : ∀ {ds} → Tensor ds → (k : ℕ) → Tensor (map (_^ k) ds)
  power T zero _ = 1#
  power {ds} T (suc k) = kron (power-step ds k) T (power T k)
