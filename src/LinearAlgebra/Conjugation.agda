{-# OPTIONS --safe --without-K #-}
-- Conjugation by an invertible matrix: δ ↦ g·δ·h with g·h = h·g = I.
--
-- It is multiplicative (`conj-mul`), so it preserves square-zero matrices (`conj-square-zero`); it is inverted by
-- conjugation with (h, g) (`conj-inv`); it preserves rank (`conj-rank`); and it carries ker δ onto ker (g·δ·h) by
-- v ↦ g·v (`conj-kernel`, `conj-kernel⁻¹`). These are the facts needed to count square-zero operators with a given
-- vector in the kernel by symmetry (atg_11 §6).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.Conjugation {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; Kernel; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id; rank-transpose; dot-row; dot-sym)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; zero-left; zero-right; Id-left; Id-right; ∙-transpose)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using () renaming (rank-cong to rank-cong′)
open CommutativeRing Field using (0#; zeroʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

private
  rank-cong≈ : ∀ {m n} {X Y : Matrix m n} → X ≈ Y → Solve.rank X ≡ Solve.rank Y
  rank-cong≈ = rank-cong′

module _ {n} (g h : Matrix n n) where

  conj : Matrix n n → Matrix n n
  conj δ = (g ∙ δ) ∙ h

  module _ (HG : h ∙ g ≈ Id n) where

    cancel-left : ∀ (X : Matrix n n) → h ∙ (g ∙ X) ≈ X
    cancel-left X = ≈-trans (≈-sym (∙-assoc h g X)) (≈-trans (∙-congˡ X HG) (Id-left X))

    cancel-right : ∀ (X : Matrix n n) → (X ∙ h) ∙ g ≈ X
    cancel-right X = ≈-trans (∙-assoc X h g) (≈-trans (∙-congʳ X HG) (Id-right X))

    conj-mul : ∀ (δ ε : Matrix n n) → conj δ ∙ conj ε ≈ conj (δ ∙ ε)
    conj-mul δ ε = ≈-trans (≈-sym (∙-assoc ((g ∙ δ) ∙ h) (g ∙ ε) h))
      (∙-congˡ h (≈-trans (∙-assoc (g ∙ δ) h (g ∙ ε))
        (≈-trans (∙-congʳ (g ∙ δ) (cancel-left ε)) (∙-assoc g δ ε))))

    conj-zero : ∀ (δ : Matrix n n) → (∀ i j → δ i j ≡ 0#) → ∀ i j → conj δ i j ≡ 0#
    conj-zero δ z i j = zero-left {A = g ∙ δ} h (zero-right g {B = δ} z) i j

    conj-square-zero : ∀ (δ : Matrix n n) → (∀ i j → (δ ∙ δ) i j ≡ 0#) → ∀ i j → (conj δ ∙ conj δ) i j ≡ 0#
    conj-square-zero δ sz i j = trans (conj-mul δ δ i j) (conj-zero (δ ∙ δ) sz i j)

    -- Conjugation by (h, g) undoes conjugation by (g, h).
    conj-inv : ∀ (δ : Matrix n n) → (h ∙ (conj δ)) ∙ g ≈ δ
    conj-inv δ = ≈-trans (∙-congˡ g (≈-trans (≈-sym (∙-assoc h (g ∙ δ) h)) (∙-congˡ h (cancel-left δ)))) (cancel-right δ)

  -- Rank does not increase under multiplication on either side.
  rank-left : ∀ (M A : Matrix n n) → Solve.rank (M ∙ A) ≤ Solve.rank A
  rank-left M A = rank-product M A

  rank-right : ∀ (A B : Matrix n n) → Solve.rank (A ∙ B) ≤ Solve.rank A
  rank-right A B = NP.≤-trans (NP.≤-reflexive (sym (rank-transpose (A ∙ B))))
    (NP.≤-trans (NP.≤-reflexive (rank-cong≈ (∙-transpose A B)))
      (NP.≤-trans (rank-product (B ᵀ) (A ᵀ)) (NP.≤-reflexive (rank-transpose A))))

  module _ (GH : g ∙ h ≈ Id n) (HG : h ∙ g ≈ Id n) where
    conj-rank : ∀ (δ : Matrix n n) → Solve.rank (conj δ) ≡ Solve.rank δ
    conj-rank δ = NP.≤-antisym down up
      where
      down : Solve.rank (conj δ) ≤ Solve.rank δ
      down = NP.≤-trans (rank-right (g ∙ δ) h) (rank-left g δ)
      up : Solve.rank δ ≤ Solve.rank (conj δ)
      up = NP.≤-trans (NP.≤-reflexive (sym (rank-cong≈ (conj-inv HG δ))))
        (NP.≤-trans (rank-right (h ∙ conj δ) g) (rank-left h (conj δ)))

-- Matrix–vector product.
act : ∀ {n} → Matrix n n → Row n → Row n
act g v a = dot (g a) v

private
  dot-zeroʳ : ∀ {n} (r x : Row n) → (∀ i → x i ≡ 0#) → dot r x ≡ 0#
  dot-zeroʳ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (CommutativeRing._*_ Field (r i)) (z i)) (zeroʳ (r i)))) (sum-zero n)

  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

module _ {n} (g h : Matrix n n) (HG : h ∙ g ≈ Id n) where

  act-act : ∀ v a → act h (act g v) a ≡ v a
  act-act v a = trans (sym (Product.assoc h g a v)) (trans (dot-congˡ ((h ∙ g) a) (Id n a) v (HG a)) (dot-row a v))

  -- v ∈ ker δ ⇒ g·v ∈ ker (g·δ·h).
  conj-kernel : ∀ (δ : Matrix n n) v → Kernel δ v → Kernel (conj g h δ) (act g v)
  conj-kernel δ v kv a = trans (Product.assoc (g ∙ δ) h a (act g v))
    (trans (dot-cong ((g ∙ δ) a) (act-act v))
      (trans (Product.assoc g δ a v) (dot-zeroʳ (g a) _ kv)))

-- The converse: g·v ∈ ker (g·δ·h) ⇒ v ∈ ker δ.
conj-kernel⁻¹ : ∀ {n} (g h : Matrix n n) → g ∙ h ≈ Id n → h ∙ g ≈ Id n → ∀ (δ : Matrix n n) v →
  Kernel (conj g h δ) (act g v) → Kernel δ v
conj-kernel⁻¹ g h GH HG δ v k a =
  trans (dot-congˡ (δ a) (conj h g (conj g h δ) a) v (λ j → sym (conj-inv g h HG δ a j)))
    (trans (sym (dot-cong (conj h g (conj g h δ) a) (act-act g h HG v)))
      (conj-kernel h g GH (conj g h δ) (act g v) k a))
