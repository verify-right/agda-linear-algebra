{-# OPTIONS --safe --without-K #-}
-- Tensor product of finite tensors (shape concatenation) and its
-- compatibility with the local action:
--   act (As ++ Bs) (S ⊗ T) ≈ act As S ⊗ act Bs T,
-- hence restrictions multiply (`restricts-⊗`).
-- Source: `kroneckerTensor` and `Restricts.kron_congr` in
-- asymptotic-tensor-rank-semicontinuity (TensorSemiring.lean); the shape
-- of S ⊗ T is the concatenation, not the flattened product dimension.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Product {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R

⊗ : ∀ {ds es} → Tensor ds → Tensor es → Tensor (ds ++ es)
⊗ {[]}     S T k        = S tt * T k
⊗ {d ∷ ds} S T (i , is) = ⊗ (tail-at S i) T is

_++ᴹ_ : ∀ {es ds es′ ds′} → Maps es ds → Maps es′ ds′ → Maps (es ++ es′) (ds ++ ds′)
[]       ++ᴹ Bs = Bs
(A ∷ As) ++ᴹ Bs = A ∷ (As ++ᴹ Bs)

-- ⊗ is linear in its first argument.
⊗-sum-scale : ∀ {ds es} {n} (a : Fin n → Carrier) (U : Fin n → Tensor ds) (V : Tensor es) →
  ⊗ (λ is → sum {n} (λ i → a i * U i is)) V ≈ᵗ λ ks → sum {n} (λ i → a i * ⊗ (U i) V ks)
⊗-sum-scale {[]} {n = n} a U V k = begin
  sum {n} (λ i → a i * U i tt) * V k
    ≈⟨ *-distribʳ-sum {n} (V k) (λ i → a i * U i tt) ⟩
  sum {n} (λ i → a i * U i tt * V k)
    ≈⟨ sum-cong-≋ {n} (λ i → *-assoc _ _ _) ⟩
  sum {n} (λ i → a i * (U i tt * V k)) ∎
⊗-sum-scale {d ∷ ds} a U V (j , js) =
  ⊗-sum-scale a (λ i is → U i (j , is)) V js

act-⊗ : ∀ {es ds es′ ds′} (As : Maps es ds) (Bs : Maps es′ ds′) (S : Tensor ds) (T : Tensor ds′) →
  act (As ++ᴹ Bs) (⊗ S T) ≈ᵗ ⊗ (act As S) (act Bs T)
act-⊗ []       Bs S T k = act-scale Bs (S tt) T k
act-⊗ (_∷_ {d = d} A As) Bs S T (j , js) = begin
  sum {d} (λ i → A j i * act (As ++ᴹ Bs) (⊗ (tail-at S i) T) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-⊗ As Bs (tail-at S i) T js)) ⟩
  sum {d} (λ i → A j i * ⊗ (act As (tail-at S i)) (act Bs T) js)
    ≈⟨ sym (⊗-sum-scale {n = d} (A j) (λ i → act As (tail-at S i)) (act Bs T) js) ⟩
  ⊗ (λ is → sum {d} (λ i → A j i * act As (tail-at S i) is)) (act Bs T) js ∎

restricts-⊗ : ∀ {ds es ds′ es′} {S : Tensor ds} {T : Tensor es} {S′ : Tensor ds′} {T′ : Tensor es′} →
  Restricts S T → Restricts S′ T′ → Restricts (⊗ S S′) (⊗ T T′)
restricts-⊗ {S = S} {S′ = S′} (restricts As p) (restricts Bs q) =
  restricts (As ++ᴹ Bs) λ k → trans (act-⊗ As Bs S S′ k) (⊗-cong p q k)
  where
  ⊗-cong : ∀ {ds es} {S S′ : Tensor ds} {T T′ : Tensor es} → S ≈ᵗ S′ → T ≈ᵗ T′ → ⊗ S T ≈ᵗ ⊗ S′ T′
  ⊗-cong {[]}     e f k        = *-cong (e tt) (f k)
  ⊗-cong {d ∷ ds} e f (i , is) = ⊗-cong (λ x → e (i , x)) f is
