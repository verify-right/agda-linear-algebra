{-# OPTIONS --safe --without-K #-}
-- A subadditive defect d(g∘f) ≤ d g + d f has a canonical correction c = (d g + d f) ∸ d(g∘f), and
--     d(g∘f) + c ≡ d g + d f          (an `ExactLaw`),
-- c is the only natural number with this property, and for an associative composition the corrections satisfy
--     c(h, g∘f) + c(g, f) ≡ c(h∘g, f) + c(h, g)        (both sides equal  d h + d g + d f ∸ d(h∘g∘f)).
-- Clients: `Arithmetic.DefectSubadditiveSaturation`.
module Arithmetic.DefectSubadditive where

open import Data.Nat.Base using (ℕ; _+_; _∸_; _≤_)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.DefectExactLawCore
open import Data.Nat.Tactic.RingSolver using (solve-∀)

-- The law is the identity m + (n ∸ m) = n for m ≤ n.
canonical-exact : ∀ {t s} → t ≤ s → ExactLaw t (s ∸ t) 0 s
canonical-exact {t} {s} le = record { exact = N.m+[n∸m]≡n le }

-- The correction is unique.
correction-unique : ∀ {t c c′ o s} → ExactLaw t c o s → ExactLaw t c′ o s → c ≡ c′
correction-unique {t} {c} {c′} e e′ = N.+-cancelˡ-≡ t c c′ (PE.trans (exact e) (PE.sym (exact e′)))

-- Arithmetic core of associativity: the sum of two corrections is determined by d h + d g + d f and the total defect.
private
  sh1 : ∀ x t c1 c2 h g f → x + (t + (c1 + c2)) ≡ (t + c1) + (x + c2)
  sh1 = solve-∀
  sh2 : ∀ x h g f → (h + x) + (g + f) ≡ x + (h + (g + f))
  sh2 = solve-∀
  sh3 : ∀ y t c3 c4 h g f → y + (t + (c3 + c4)) ≡ (t + c3) + (y + c4)
  sh3 = solve-∀
  sh4 : ∀ y h g f → (y + f) + (h + g) ≡ y + (h + (g + f))
  sh4 = solve-∀

  total : ∀ {t x c1 c2 h g f} → t + c1 ≡ h + x → x + c2 ≡ g + f → t + (c1 + c2) ≡ h + (g + f)
  total {t} {x} {c1} {c2} {h} {g} {f} e1 e2 = N.+-cancelˡ-≡ x _ _
    (PE.trans (sh1 x t c1 c2 h g f) (PE.trans (PE.cong₂ _+_ e1 e2) (sh2 x h g f)))

  total′ : ∀ {t y c3 c4 h g f} → t + c3 ≡ y + f → y + c4 ≡ h + g → t + (c3 + c4) ≡ h + (g + f)
  total′ {t} {y} {c3} {c4} {h} {g} {f} e3 e4 = N.+-cancelˡ-≡ y _ _
    (PE.trans (sh3 y t c3 c4 h g f) (PE.trans (PE.cong₂ _+_ e3 e4) (PE.trans (sh4 y h g f) PE.refl)))

module _ {A : Set} (_∘_ : A → A → A) (d : A → ℕ) where

  Subadditive : Set
  Subadditive = ∀ g f → d (g ∘ f) ≤ d g + d f

  module _ (sub : Subadditive) where

    corr : A → A → ℕ
    corr g f = (d g + d f) ∸ d (g ∘ f)

    corr-law : ∀ g f → ExactLaw (d (g ∘ f)) (corr g f) (d g) (d f)
    corr-law g f = record { exact = N.m+[n∸m]≡n (sub g f) }

    corr-canonical : ∀ g f {c} → ExactLaw (d (g ∘ f)) c (d g) (d f) → c ≡ corr g f
    corr-canonical g f e = correction-unique e (corr-law g f)

    -- Associativity coherence.  Hypothesis: d does not see the bracketing.  Subadditivity is only used
    -- to make the corrections exact.
    corr-assoc : (∀ h g f → d (h ∘ (g ∘ f)) ≡ d ((h ∘ g) ∘ f))
               → ∀ h g f → corr h (g ∘ f) + corr g f ≡ corr (h ∘ g) f + corr h g
    corr-assoc ad h g f = N.+-cancelˡ-≡ (d ((h ∘ g) ∘ f)) _ _ (PE.trans lhs (PE.sym rhs))
      where
        L R : ℕ
        L = corr h (g ∘ f) + corr g f
        R = corr (h ∘ g) f + corr h g
        lhs : d ((h ∘ g) ∘ f) + L ≡ d h + (d g + d f)
        lhs = PE.trans (PE.cong (_+ L) (PE.sym (ad h g f)))
                (total {d (h ∘ (g ∘ f))} {d (g ∘ f)} {corr h (g ∘ f)} {corr g f} {d h} {d g} {d f} (exact (corr-law h (g ∘ f))) (exact (corr-law g f)))
        rhs : d ((h ∘ g) ∘ f) + R ≡ d h + (d g + d f)
        rhs = total′ {d ((h ∘ g) ∘ f)} {d (h ∘ g)} {corr (h ∘ g) f} {corr h g} {d h} {d g} {d f} (exact (corr-law (h ∘ g) f)) (exact (corr-law h g))
