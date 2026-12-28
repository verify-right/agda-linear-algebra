{-# OPTIONS --safe --without-K #-}
-- Enumeration of a finite decidable subset by Fin n.
--
-- For S : Fin m → Bool, `enum S` gives n (the number of elements of S), an injective map
-- elt : Fin n → Fin m with image exactly {y | S y = true}, and an explicit index
-- for each member. No counting by cardinality is used; the index is computed.
module Finite.Enum where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

record Enumeration {m} (S : Fin m → Bool) : Set where
  field
    n     : ℕ
    elt   : Fin n → Fin m
    in-S  : ∀ k → S (elt k) ≡ true
    inj   : ∀ {k l} → elt k ≡ elt l → k ≡ l
    index : ∀ y → S y ≡ true → Σ (Fin n) (λ k → elt k ≡ y)

open Enumeration

fs-inj : ∀ {m} {a b : Fin m} → fs a ≡ fs b → a ≡ b
fs-inj refl = refl

-- One step of the enumeration: extend an enumeration of the tail by the head.
step : ∀ {m} (S : Fin (suc m) → Bool) → Enumeration (λ y → S (fs y)) → ∀ b → S fz ≡ b → Enumeration S
step S E′ true eq = record
  { n = suc (n E′)
  ; elt = λ { fz → fz ; (fs k) → fs (elt E′ k) }
  ; in-S = λ { fz → eq ; (fs k) → in-S E′ k }
  ; inj = λ { {fz} {fz} _ → refl ; {fs k} {fs l} e → cong fs (inj E′ (fs-inj e)) }
  ; index = λ { fz _ → fz , refl ; (fs y) h → let k , e = index E′ y h in fs k , cong fs e }
  }
step S E′ false eq = record
  { n = n E′
  ; elt = λ k → fs (elt E′ k)
  ; in-S = in-S E′
  ; inj = λ e → inj E′ (fs-inj e)
  ; index = λ { fz h → case-false (trans (sym eq) h) ; (fs y) h → let k , e = index E′ y h in k , cong fs e }
  }
  where
  case-false : ∀ {A : Set} → false ≡ true → A
  case-false ()

enum : ∀ {m} (S : Fin m → Bool) → Enumeration S
enum {zero} S = record { n = 0 ; elt = λ () ; in-S = λ () ; inj = λ { {()} } ; index = λ () }
enum {suc m} S = step S (enum (λ y → S (fs y))) (S fz) refl
