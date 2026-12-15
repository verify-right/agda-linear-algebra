{-# OPTIONS --safe --without-K #-}
-- Finite tensors over a commutative semiring and their local action.
--
-- A shape is a list of leg dimensions. An index is a dependent tuple
-- with one `Fin d` per leg, and a tensor assigns a coefficient to each
-- index. A family of matrices, one per leg, acts on a tensor by
--   act (A₁ ∷ … ∷ Aₙ) T (j₁,…,jₙ) = Σ_{i} T(i₁,…,iₙ) Π_s A_s(j_s,i_s),
-- computed one leg at a time (the mode products). The family type
-- `Maps es ds` is indexed by both shapes, so the numbers of legs agree.
-- Results: congruence, identity, composition (`act-comp`), and
-- linearity of `act` in the tensor.
-- Source: `TensorK`, `identityK` and the local-action composition in
-- asymptotic-tensor-rank-semicontinuity (Prerequisites/TensorK.lean);
-- here specialised to the Cartesian fragment with list-indexed shapes.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Finite {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring public
  using (Matrix; _≋_; _·_; I; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; sum-zero; delta-left)
import Matrix.Base semiring as M

open import Tensor.Index public

Tensor : Shape → Set c
Tensor ds = Index ds → Carrier

infix 4 _≈ᵗ_
_≈ᵗ_ : ∀ {ds} → Tensor ds → Tensor ds → Set ℓ
S ≈ᵗ T = ∀ i → S i ≈ T i

-- One matrix per leg: output shape es, input shape ds.
data Maps : Shape → Shape → Set c where
  []  : Maps [] []
  _∷_ : ∀ {e d es ds} → Matrix e d → Maps es ds → Maps (e ∷ es) (d ∷ ds)

idMaps : ∀ ds → Maps ds ds
idMaps []       = []
idMaps (d ∷ ds) = I {d} ∷ idMaps ds

infixl 7 _⊙_
_⊙_ : ∀ {es fs ds} → Maps es fs → Maps fs ds → Maps es ds
[]       ⊙ []       = []
(A ∷ As) ⊙ (B ∷ Bs) = (A · B) ∷ (As ⊙ Bs)

-- Pointwise equality of matrix families.
data _≋ᵐ_ : ∀ {es ds} → Maps es ds → Maps es ds → Set (c ⊔ ℓ) where
  []  : [] ≋ᵐ []
  _∷_ : ∀ {e d es ds} {A A′ : Matrix e d} {As As′ : Maps es ds} →
        A ≋ A′ → As ≋ᵐ As′ → (A ∷ As) ≋ᵐ (A′ ∷ As′)

≋ᵐ-refl : ∀ {es ds} {As : Maps es ds} → As ≋ᵐ As
≋ᵐ-refl {As = []}     = []
≋ᵐ-refl {As = A ∷ As} = M.≋-refl ∷ ≋ᵐ-refl

-- The first leg is split off, which makes `act` structurally recursive.
tail-at : ∀ {d ds} → Tensor (d ∷ ds) → Fin d → Tensor ds
tail-at T i is = T (i , is)

act : ∀ {es ds} → Maps es ds → Tensor ds → Tensor es
act []       T tt       = T tt
act (A ∷ As) T (j , js) = sum (λ i → A j i * act As (tail-at T i) js)

------------------------------------------------------------------------
-- Congruence

act-cong : ∀ {es ds} {As As′ : Maps es ds} {S T : Tensor ds} →
  As ≋ᵐ As′ → S ≈ᵗ T → act As S ≈ᵗ act As′ T
act-cong []         e tt       = e tt
act-cong (a ∷ as) e (j , js) =
  sum-cong-≋ (λ i → *-cong (a j i) (act-cong as (λ is → e (i , is)) js))

------------------------------------------------------------------------
-- Linearity in the tensor

act-scale : ∀ {es ds} (As : Maps es ds) (x : Carrier) (T : Tensor ds) →
  act As (λ i → x * T i) ≈ᵗ λ j → x * act As T j
act-scale []       x T tt       = refl
act-scale (_∷_ {d = d} A As) x T (j , js) = begin
  sum {d} (λ i → A j i * act As (λ is → x * T (i , is)) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-scale As x (tail-at T i) js)) ⟩
  sum {d} (λ i → A j i * (x * act As (tail-at T i) js))
    ≈⟨ sum-cong-≋ {d} (λ i → swap-scalar (A j i) x (act As (tail-at T i) js)) ⟩
  sum {d} (λ i → x * (A j i * act As (tail-at T i) js))
    ≈⟨ sym (*-distribˡ-sum {d} x (λ i → A j i * act As (tail-at T i) js)) ⟩
  x * sum {d} (λ i → A j i * act As (tail-at T i) js) ∎
  where
  swap-scalar : ∀ a x y → a * (x * y) ≈ x * (a * y)
  swap-scalar a x y = trans (sym (*-assoc a x y)) (trans (*-cong (*-comm a x) refl) (*-assoc x a y))

-- `act` commutes with finite sums of tensors.
act-sum : ∀ {es ds} (As : Maps es ds) {n} (F : Fin n → Tensor ds) →
  act As (λ i → sum {n} (λ k → F k i)) ≈ᵗ λ j → sum {n} (λ k → act As (F k) j)
act-sum []       {n} F tt = refl
act-sum (_∷_ {d = d} A As) {n} F (j , js) = begin
  sum {d} (λ i → A j i * act As (λ is → sum {n} (λ k → F k (i , is))) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-sum As (λ k → tail-at (F k) i) js)) ⟩
  sum {d} (λ i → A j i * sum {n} (λ k → act As (tail-at (F k) i) js))
    ≈⟨ sum-cong-≋ {d} (λ i → *-distribˡ-sum {n} (A j i) (λ k → act As (tail-at (F k) i) js)) ⟩
  sum {d} (λ i → sum {n} (λ k → A j i * act As (tail-at (F k) i) js))
    ≈⟨ ∑-comm {d} {n} (λ i k → A j i * act As (tail-at (F k) i) js) ⟩
  sum {n} (λ k → sum {d} (λ i → A j i * act As (tail-at (F k) i) js)) ∎

------------------------------------------------------------------------
-- Identity and composition

act-id : ∀ ds (T : Tensor ds) → act (idMaps ds) T ≈ᵗ T
act-id []       T tt       = refl
act-id (d ∷ ds) T (j , js) = begin
  sum {d} (λ i → I j i * act (idMaps ds) (tail-at T i) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-id ds (tail-at T i) js)) ⟩
  sum {d} (λ i → I j i * T (i , js))
    ≈⟨ delta-left j (λ i → T (i , js)) ⟩
  T (j , js) ∎

act-comp : ∀ {es fs ds} (As : Maps es fs) (Bs : Maps fs ds) (T : Tensor ds) →
  act (As ⊙ Bs) T ≈ᵗ act As (act Bs T)
act-comp []       []       T tt = refl
act-comp (_∷_ {d = f} A As) (_∷_ {d = d} B Bs) T (j , js) = sym (begin
  sum {f} (λ i → A j i * act As (λ is → act (B ∷ Bs) T (i , is)) js)
    ≈⟨ sum-cong-≋ {f} (λ i → *-cong refl (inner i)) ⟩
  sum {f} (λ i → A j i * sum {d} (λ k → B i k * y k))
    ≈⟨ sum-cong-≋ {f} (λ i → *-distribˡ-sum {d} (A j i) (λ k → B i k * y k)) ⟩
  sum {f} (λ i → sum {d} (λ k → A j i * (B i k * y k)))
    ≈⟨ ∑-comm {f} {d} (λ i k → A j i * (B i k * y k)) ⟩
  sum {d} (λ k → sum {f} (λ i → A j i * (B i k * y k)))
    ≈⟨ sum-cong-≋ {d} (λ k → sum-cong-≋ {f} (λ i → sym (*-assoc _ _ _))) ⟩
  sum {d} (λ k → sum {f} (λ i → A j i * B i k * y k))
    ≈⟨ sum-cong-≋ {d} (λ k → sym (*-distribʳ-sum {f} (y k) (λ i → A j i * B i k))) ⟩
  sum {d} (λ k → sum {f} (λ i → A j i * B i k) * y k) ∎)
  where
  y : Fin d → Carrier
  y k = act (As ⊙ Bs) (tail-at T k) js
  inner : ∀ i → act As (λ is → act (B ∷ Bs) T (i , is)) js ≈ sum {d} (λ k → B i k * y k)
  inner i = begin
    act As (λ is → sum {d} (λ k → B i k * act Bs (tail-at T k) is)) js
      ≈⟨ act-sum As {d} (λ k is → B i k * act Bs (tail-at T k) is) js ⟩
    sum {d} (λ k → act As (λ is → B i k * act Bs (tail-at T k) is) js)
      ≈⟨ sum-cong-≋ {d} (λ k → act-scale As (B i k) (act Bs (tail-at T k)) js) ⟩
    sum {d} (λ k → B i k * act As (act Bs (tail-at T k)) js)
      ≈⟨ sum-cong-≋ {d} (λ k → *-cong refl (sym (act-comp As Bs (tail-at T k) js))) ⟩
    sum {d} (λ k → B i k * y k) ∎
