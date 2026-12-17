{-# OPTIONS --safe --without-K #-}
-- Split the coefficient product at the first leg. Its exponent is
-- either zero (remove that leg) or positive (drop one coefficient).
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Tensor.Extraction {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open import Tensor.Finite R
open import Tensor.Decomposition R
open import Tensor.Degeneration R P L using (Approx; approx)
import Tensor.Finite P as F
import Tensor.Decomposition P as D
open Tensor.Coefficients.Laws L
open import Data.Nat.Base as N using (ℕ; suc; zero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Unit.Base using (tt)

-- The free exponents are those of all legs except the last.
slots : ℕ → ℕ → ℕ
slots zero h = 1
slots (suc m) zero = 1
slots (suc m) (suc h) = slots m (suc h) N.+ slots (suc m) h

private
  atZero : ∀ {ds} → D.Pure ds → Pure ds
  atZero D.[] = []
  atZero (u D.∷ us) = (λ i → coeff (u i) 0) ∷ atZero us

  zero-law : ∀ {ds} (u : D.Pure ds) x → value (atZero u) x ≈ coeff (D.value u x) 0
  zero-law D.[] tt = sym unit
  zero-law (u D.∷ us) (i , is) =
    trans (*-cong refl (zero-law us is)) (sym (start (u i) (D.value us is)))

  single : ∀ a → a * 1# + 0# ≈ a
  single a = trans (+-identityʳ _) (*-identityʳ _)

  split : ∀ {d ds} (h : ℕ) (u : D.Pure (d ∷ ds)) →
    Exact (λ x → coeff (D.value u x) h) (slots (length ds) h)
  split {ds = []} h (u D.∷ D.[]) = exact (λ _ → (λ i → coeff (u i) h) ∷ [])
    λ { (i , tt) → trans (single _) (sym (respect (S.*-identityʳ (u i)) h)) }
  split {ds = _ ∷ _} zero u = exact (λ _ → atZero u)
    λ x → trans (+-identityʳ _) (zero-law u x)
  split {ds = e ∷ ds} (suc h) (u D.∷ us) = exact (append f g) proof
    where
    left = split (suc h) us
    right = split h ((λ i → tail (u i)) D.∷ us)
    f = λ j → (λ i → coeff (u i) 0) ∷ Exact.terms left j
    g = Exact.terms right
    proof : eval (append f g) ≈ᵗ (λ x → coeff (D.value (u D.∷ us) x) (suc h))
    proof (i , is) = trans (append-law f g (i , is))
      (trans (+-cong (trans (sym (*-distribˡ-sum (coeff (u i) 0)
          (λ j → value (Exact.terms left j) is))) (*-cong refl (Exact.sound left is)))
        (Exact.sound right (i , is))) (sym (step (u i) (D.value us is) h)))

  sum-law : ∀ {r} (f : Fin r → S.Carrier) h →
    sum (λ j → coeff (f j) h) ≈ coeff (F.sum f) h
  sum-law {zero} f h = sym (nil h)
  sum-law {suc r} f h = trans (+-cong refl (sum-law (λ j → f (suc j)) h))
    (sym (plus (f zero) (F.sum (λ j → f (suc j))) h))

extract : ∀ {d ds h r} {T : Tensor (d ∷ ds)} → Approx T h r →
  Exact T (r N.* slots (length ds) h)
extract {h = h} (approx f e) = exact (flatten terms) λ x →
  trans (flatten-law terms x) (trans (sum-cong-≋ (λ j → Exact.sound (split h (f j)) x))
    (trans (sum-law (λ j → D.value (f j) x) h) (proj₂ (e x))))
  where terms = λ j → Exact.terms (split h (f j))
