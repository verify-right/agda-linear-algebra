{-# OPTIONS --safe --without-K #-}
-- A one-time pad with a parity constraint on the coins.
--
-- Coins r ∈ 𝔽₂² with r₀ + r₁ = 0 (C = [1 1]); the witness enters the first output (A = [1;0]).
--   * The view (w + r₀, r₁) hides w: `decide` returns a certificate only if (1,0) ∈ im (M·N) = span (1,1); it does not.
--   * The view (w + r₀) alone hides w: `decide` returns a certificate.
module LinearAlgebra.HidingCertificateF2 where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import LinearAlgebra.HidingCertificate isField inverse nontrivial using (decide)

private
  C : Fin 1 → Fin 2 → F
  C _ _ = i

  both : Fin 2 → Fin 2 → F
  both zero zero = i
  both (suc zero) (suc zero) = i
  both _ _ = o

  first : Fin 1 → Fin 2 → F
  first _ zero = i
  first _ (suc zero) = o

  enters-first : Fin 2 → Fin 1 → F
  enters-first zero _ = i
  enters-first (suc zero) _ = o

  one : Fin 1 → Fin 1 → F
  one _ _ = i

  certified : ∀ {a b} {X : Set a} {Y : Set b} → X ⊎ Y → Bool
  certified (inj₁ _) = true
  certified (inj₂ _) = false

both-outputs-leak : certified (decide C both enters-first one) ≡ false
both-outputs-leak = refl

one-output-hides : certified (decide C first one one) ≡ true
one-output-hides = refl
