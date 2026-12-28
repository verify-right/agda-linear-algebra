{-# OPTIONS --safe --without-K #-}
module Tensor.Legwise where

open import Algebra.Bundles using (CommutativeSemiring)
open import Tensor.Index
open import Data.Nat.Base using (ℕ; suc; zero; _^_) renaming (_*_ to _×ₙ_; _+_ to _+ₙ_)
open import Data.List.Base using ([]; _∷_; map)
open import Data.Fin.Base using (Fin; combine; remQuot; splitAt)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂) renaming (refl to ≡-refl)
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

-- The index whose two parts are given.
pairIx : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Index ds → Index es → Index fs
pairIx end tt tt = tt
pairIx (leg z) (i , is) (j , js) = combine i j , pairIx z is js

unpair-pairIx : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (i : Index ds) (j : Index es) →
  unpair z (pairIx z i j) ≡ (i , j)
unpair-pairIx end tt tt = ≡-refl
unpair-pairIx (leg z) (i , is) (j , js) =
  cong₂ (λ p q → (proj₁ p , proj₁ q) , (proj₂ p , proj₂ q)) (remQuot-combine i j) (unpair-pairIx z is js)

pairIx-unpair : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (i : Index fs) →
  pairIx z (proj₁ (unpair z i)) (proj₂ (unpair z i)) ≡ i
pairIx-unpair end tt = ≡-refl
pairIx-unpair (leg {d} {e} z) (i , is) = cong₂ _,_ (combine-remQuot {d} e i) (pairIx-unpair z is)

module Ops {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R hiding (zero)
  open Tensor.Finite R
  open Tensor.Decomposition R
  open Matrix.Kronecker R using (sum-product)
  open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)

  kron : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Tensor ds → Tensor es → Tensor fs
  kron z T U i = T (proj₁ (unpair z i)) * U (proj₂ (unpair z i))

  kron-pairIx : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (T : Tensor ds) (U : Tensor es) i j →
    kron z T U (pairIx z i j) ≈ T i * U j
  kron-pairIx z T U i j = reflexive (cong (λ p → T (proj₁ p) * U (proj₂ p)) (unpair-pairIx z i j))

  pair : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Pure ds → Pure es → Pure fs
  pair end [] [] = []
  pair (leg {d} {e} z) (u ∷ us) (v ∷ vs) =
    (λ i → u (proj₁ (remQuot {d} e i)) * v (proj₂ (remQuot {d} e i))) ∷ pair z us vs

  pair-law : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (u : Pure ds) (v : Pure es) →
    value (pair z u v) ≈ᵗ kron z (value u) (value v)
  pair-law end [] [] tt = sym (*-identityˡ _)
  pair-law (leg z) (u ∷ us) (v ∷ vs) (i , is) =
    trans (*-cong refl (pair-law z us vs is)) (medial _ _ _ _)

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
