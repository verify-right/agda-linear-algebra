{-# OPTIONS --safe --without-K #-}
-- Linearity of the residual and freshness of the next row, for the greedy column flush.
--
-- For a biorthogonal system L (Arithmetic.BiorthogonalExtension) and a functional q, the Schur functional of
-- the next greedy step is ℓ(v) = q(res L v). It is affine along rays v + s·w (`ℓ-affine`), and ℓ(z) = q(z) = 1 at
-- a dual vector z of q that the earlier functionals annihilate (`ℓ-fresh`). So ℓ is nonzero, with an explicit witness.
-- `Span G` is the closure of a generating predicate G under 0, +, scalar multiples and ≈ᴹ.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (Level; _⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.FlushState {c ℓ m ℓm} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) m ℓm)
  (let module K = CommutativeRing R)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Arithmetic.BiorthogonalExtension R V inv
import Relation.Binary.Reasoning.Setoid Ksetoid as KR
import Relation.Binary.Reasoning.Setoid ≈ᴹ-setoid as VR
import Algebra.Properties.CommutativeSemigroup as CS
open import Algebra.Bundles using (CommutativeMonoid)
open CS (CommutativeMonoid.commutativeSemigroup +ᴹ-commutativeMonoid) using (medial)

-- Closure of a generating set.
data Span {g} (G : Vec → Set g) : Vec → Set (c ⊔ m ⊔ ℓm ⊔ g) where
  gen : ∀ {x} → G x → Span G x
  span0 : Span G 0ᴹ
  span+ : ∀ {x y} → Span G x → Span G y → Span G (x +ᴹ y)
  span* : ∀ {x} a → Span G x → Span G (a *ₗ x)
  span≈ : ∀ {x y} → x ≈ᴹ y → Span G x → Span G y

Span-mono : ∀ {g} {G G′ : Vec → Set g} → (∀ {x} → G x → G′ x) → ∀ {x} → Span G x → Span G′ x
Span-mono f (gen g) = gen (f g)
Span-mono f span0 = span0
Span-mono f (span+ a b) = span+ (Span-mono f a) (Span-mono f b)
Span-mono f (span* a x) = span* a (Span-mono f x)
Span-mono f (span≈ e x) = span≈ e (Span-mono f x)

-- proj and res are affine along rays.
proj-affine : ∀ {L} → LinAll L → ∀ v s w → proj L (v +ᴹ s *ₗ w) ≈ᴹ proj L v +ᴹ s *ₗ proj L w
proj-affine {[]} [] v s w = ≈ᴹ-sym (≈ᴹ-trans (+ᴹ-congˡ (*ₗ-zeroʳ s)) (+ᴹ-identityʳ 0ᴹ))
proj-affine {(q , w′) ∷ L} (l ∷ ls) v s w = let open VR in begin
  q (v +ᴹ s *ₗ w) *ₗ w′ +ᴹ proj L (v +ᴹ s *ₗ w)
    ≈⟨ +ᴹ-cong (*ₗ-cong (q-comb l v s w) ≈ᴹ-refl) (proj-affine ls v s w) ⟩
  (q v + s * q w) *ₗ w′ +ᴹ (proj L v +ᴹ s *ₗ proj L w)
    ≈⟨ +ᴹ-cong (*ₗ-distribʳ w′ (q v) (s * q w)) ≈ᴹ-refl ⟩
  (q v *ₗ w′ +ᴹ (s * q w) *ₗ w′) +ᴹ (proj L v +ᴹ s *ₗ proj L w)
    ≈⟨ medial _ _ _ _ ⟩
  (q v *ₗ w′ +ᴹ proj L v) +ᴹ ((s * q w) *ₗ w′ +ᴹ s *ₗ proj L w)
    ≈⟨ +ᴹ-congˡ (+ᴹ-congʳ (*ₗ-assoc s (q w) w′)) ⟩
  (q v *ₗ w′ +ᴹ proj L v) +ᴹ (s *ₗ (q w *ₗ w′) +ᴹ s *ₗ proj L w)
    ≈⟨ +ᴹ-congˡ (≈ᴹ-sym (*ₗ-distribˡ s _ _)) ⟩
  (q v *ₗ w′ +ᴹ proj L v) +ᴹ s *ₗ (q w *ₗ w′ +ᴹ proj L w) ∎
  where open Lin l

-- res is affine along rays.
res-affine : ∀ {L} → LinAll L → ∀ v s w → res L (v +ᴹ s *ₗ w) ≈ᴹ res L v +ᴹ s *ₗ res L w
res-affine {L} ls v s w = let open VR in begin
  (v +ᴹ s *ₗ w) +ᴹ (- 1#) *ₗ proj L (v +ᴹ s *ₗ w)
    ≈⟨ +ᴹ-congˡ (*ₗ-cong refl (proj-affine ls v s w)) ⟩
  (v +ᴹ s *ₗ w) +ᴹ (- 1#) *ₗ (proj L v +ᴹ s *ₗ proj L w)
    ≈⟨ +ᴹ-congˡ (*ₗ-distribˡ (- 1#) _ _) ⟩
  (v +ᴹ s *ₗ w) +ᴹ ((- 1#) *ₗ proj L v +ᴹ (- 1#) *ₗ (s *ₗ proj L w))
    ≈⟨ medial _ _ _ _ ⟩
  (v +ᴹ (- 1#) *ₗ proj L v) +ᴹ (s *ₗ w +ᴹ (- 1#) *ₗ (s *ₗ proj L w))
    ≈⟨ +ᴹ-congˡ (+ᴹ-congˡ (≈ᴹ-trans (≈ᴹ-sym (*ₗ-assoc _ _ _)) (≈ᴹ-trans (*ₗ-cong (*-comm _ _) ≈ᴹ-refl) (*ₗ-assoc _ _ _)))) ⟩
  res L v +ᴹ (s *ₗ w +ᴹ s *ₗ ((- 1#) *ₗ proj L w))
    ≈⟨ +ᴹ-congˡ (≈ᴹ-sym (*ₗ-distribˡ s _ _)) ⟩
  res L v +ᴹ s *ₗ res L w ∎

-- The Schur functional q ∘ res L is affine along rays.
schur-affine : ∀ {q L} → Lin q → LinAll L → ∀ v s w → q (res L (v +ᴹ s *ₗ w)) ≈ q (res L v) + s * q (res L w)
schur-affine {q} {L} lq ls v s w = trans (q-cong (res-affine ls v s w))
  (trans (q-add _ _) (+-cong refl (q-smul s _)))
  where open Lin lq

-- If the functionals of L vanish on z, then proj L z ≈ 0 and res L z ≈ z.
proj-vanish : ∀ {L z} → All (λ p → proj₁ p z ≈ 0#) L → proj L z ≈ᴹ 0ᴹ
proj-vanish [] = ≈ᴹ-refl
proj-vanish {(q , w) ∷ L} (e ∷ es) =
  ≈ᴹ-trans (+ᴹ-cong (≈ᴹ-trans (*ₗ-cong e ≈ᴹ-refl) (*ₗ-zeroˡ w)) (proj-vanish es)) (+ᴹ-identityˡ 0ᴹ)

-- Freshness: a dual vector z of q annihilated by L makes the Schur functional equal to 1 at z, hence nonzero.
schur-fresh : ¬ (1# ≈ 0#) → ∀ {q L z} → Lin q → q z ≈ 1# → All (λ p → proj₁ p z ≈ 0#) L → ¬ (q (res L z) ≈ 0#)
schur-fresh 1≢0 {q} {L} {z} lq qz zs h = 1≢0 (trans (sym qz) (trans (q-cong (≈ᴹ-sym r)) h))
  where
    open Lin lq
    r : res L z ≈ᴹ z
    r = ≈ᴹ-trans (+ᴹ-congˡ (≈ᴹ-trans (*ₗ-cong refl (proj-vanish zs)) (*ₗ-zeroʳ _))) (+ᴹ-identityʳ z)
