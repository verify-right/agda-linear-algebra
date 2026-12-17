{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Tensor.Amplification {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open import Tensor.Finite R
open import Tensor.Restriction R using (restricts)
open import Tensor.Decomposition R using (Pure; []; _∷_; value; Exact; exact)
open import Tensor.Degeneration R P L
open import Tensor.Extraction R P L using (slots; extract)
open Tensor.Coefficients.Leading R P L using (times; change)
import Tensor.Decomposition P as D
open import Tensor.Legwise
open Ops R using (power; direct; left; right; kron)
open import Data.Nat.Base as N using (ℕ; zero; suc; _^_; _≤_; _≤′_; ≤′-step; ≤′-reflexive)
import Data.Nat.Properties as NP
open import Data.List.Base using ([]; _∷_; map; length)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E

product : ∀ {ds es fs h k r s} {T : Tensor ds} {U : Tensor es} (z : Zip N._*_ ds es fs) →
  Approx T h r → Approx U k s → Approx (kron z T U) (h N.+ k) (r N.* s)
product z (approx f e) (approx g d) =
  approx (D.flatten (λ i j → Ops.pair P z (f i) (g j))) λ x →
    change (Ops.product-law P z f g x) refl (times (e (proj₁ (unpair z x))) (d (proj₂ (unpair z x))))

block : ∀ {ds es fs h r s} {T : Tensor ds} {U : Tensor es} (z : Zip N._+_ ds es fs) →
  Approx T h r → Approx U h s → Approx (direct z T U) h (r N.+ s)
block z f g = plus-same (restrict (restricts (left z) (λ _ → refl)) f)
  (restrict (restricts (right z) (λ _ → refl)) g)

promote : ∀ {d ds h k r} {T : Tensor (d ∷ ds)} → h ≤′ k → Approx T h r → Approx T k r
promote (≤′-reflexive E.refl) f = f
promote (≤′-step p) f = delay (promote p f)

block-max : ∀ {d e ds es fs h k r s} {T : Tensor (d ∷ ds)} {U : Tensor (e ∷ es)}
  (z : Zip N._+_ ds es fs) → Approx T h r → Approx U k s →
  Approx (direct (leg z) T U) (h N.⊔ k) (r N.+ s)
block-max {h = h} {k} z f g = block (leg z)
  (promote (NP.≤⇒≤′ (NP.m≤m⊔n h k)) f) (promote (NP.≤⇒≤′ (NP.m≤n⊔m h k)) g)

private
  ones : ∀ ds → Pure ds
  ones [] = []
  ones (_ ∷ ds) = (λ _ → 1#) ∷ ones ds

  all-one : ∀ ds x → value (ones ds) x ≈ 1#
  all-one [] tt = refl
  all-one (_ ∷ ds) (i , is) = trans (*-identityˡ _) (all-one ds is)

amplify : ∀ {ds h r} {T : Tensor ds} → Approx T h r → ∀ k →
  Approx (power T k) (k N.* h) (r ^ k)
amplify {ds} f zero = embed (exact (λ _ → ones (map (_^ 0) ds))
  λ x → trans (+-identityʳ _) (all-one (map (_^ 0) ds) x))
amplify {ds} f (suc k) = product (power-step ds k) f (amplify f k)

exact-power : ∀ {d ds h r} {T : Tensor (d ∷ ds)} → Approx T h r → ∀ k →
  Exact (power T k) ((r ^ k) N.* slots (length (map (_^ k) ds)) (k N.* h))
exact-power f k = extract (amplify f k)

overhead : ∀ m h → slots m h ≤ suc h ^ m
overhead zero h = NP.≤-refl
overhead (suc m) zero = NP.^-monoʳ-≤ 1 {0} {suc m} N.z≤n
overhead (suc m) (suc h) = NP.+-mono-≤ (overhead m (suc h))
  (NP.≤-trans (overhead (suc m) h)
    (NP.*-monoʳ-≤ (suc h) (NP.^-monoˡ-≤ m (NP.n≤1+n (suc h)))))
