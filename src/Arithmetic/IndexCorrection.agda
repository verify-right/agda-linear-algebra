{-# OPTIONS --safe --without-K #-}
-- A local length is the valuation of a finite index. Quotient groups
-- are given by setoids, with one representative per class.
open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Nat.Primality using (Prime)
module Arithmetic.IndexCorrection (q : ℕ) (prime : Prime (suc (suc q))) where

open import Algebra.Bundles using (Group; AbelianGroup)
open import Group.ExactIndex using (Order; Extension; positive; correction)
open import NumberTheory.Valuation q using (exponent; factorize; valuation; Factorization; multiply; exponent-unique)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

local-length : ∀ {a ℓ n} {G : Group a ℓ} → Order G n → ℕ
local-length {n = n} o = valuation n {{positive o}}

private
  products : ∀ {a b c d} → a * b ≡ c * d →
    (A : Factorization a) (B : Factorization b) (C : Factorization c) (D : Factorization d) →
    exponent A + exponent B ≡ exponent C + exponent D
  products eq A B C D = compare eq (multiply prime A B) (multiply prime C D)
    where
    compare : ∀ {m n} → m ≡ n → (F : Factorization m) (G : Factorization n) → exponent F ≡ exponent G
    compare refl = exponent-unique

-- With I ⊆ S and B(S) ⊆ T, instantiate the five groups in order as
-- (S ∩ ker B)/(I ∩ ker B), S/I, B(S)/B(I), T/B(I), T/B(S).
kernel-correction : ∀ {a b c d e α β γ δ η} {K : Group a α} {S : Group b β}
  {H : Group c γ} {T : Group d δ} {U : Group e η} {k s h t u} →
  Extension K S H → Extension H T U →
  (ko : Order K k) (so : Order S s) (ho : Order H h) (to : Order T t) (uo : Order U u) →
  local-length to + local-length ko ≡ local-length uo + local-length so
kernel-correction left right ko so ho to uo =
  products (correction left right ko so ho to uo)
    (factorize _ {{positive to}}) (factorize _ {{positive ko}})
    (factorize _ {{positive uo}}) (factorize _ {{positive so}})

open import Algebra.Morphism.Bundles using (GroupHomomorphism)
open import Data.Product.Base using (proj₂)
import Group.IndexSequence

-- I = im A. For saturation indices choose S = sat I and T = sat B(S).
-- The identity itself needs only the three finite quotient presentations.
module Indices {r s t ρ σ τ} (R : Group r ρ)
  (S : AbelianGroup s σ) (T : AbelianGroup t τ)
  (A : GroupHomomorphism (Group.rawGroup R) (AbelianGroup.rawGroup S))
  (B : GroupHomomorphism (AbelianGroup.rawGroup S) (AbelianGroup.rawGroup T)) where
  private module Seq = Group.IndexSequence R S T A B
  open Seq using (module Source; module Target; module Outer; source-sequence; target-sequence)

  module _ {i j l} (source : Order Source.quotient i)
    (target : Order Target.quotient j) (outer : Order Outer.quotient l) where
    open Seq.Indices source target outer public
    length-law : local-length target + local-length representatives ≡ local-length outer + local-length source
    length-law = kernel-correction source-sequence target-sequence representatives source (proj₂ middle) target outer
