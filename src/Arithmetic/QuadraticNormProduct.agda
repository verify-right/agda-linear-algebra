{-# OPTIONS --safe --without-K #-}
-- The norm of a ∈ ℤ[√d] is the product of the norms of the prime ideals to the valuations of a.
--
-- For a rational prime p = base q, the prime ideals 𝔭 of ℤ[√d] above p, with a ≠ 0, give a list of pairs
-- (f, v): the residue degree f (N𝔭 = pᶠ) and the valuation v = v_𝔭(a). A `PrimeData` is such a list together with the
-- local identity  Σ f·v = v_p(|N a|), that is  ∏ N𝔭^{v_𝔭(a)} = p^{v_p(|N a|)}. It is built in the three cases:
--   `split-data`    p split (a p-adic root of d, `Arithmetic.QuadraticSplitPrime`): [(1, v_𝔭), (1, v_𝔭′)].
--   `inert-data`    p inert (d a non-residue mod p, `Arithmetic.QuadraticInertPrime`): [(2, v_𝔭)].
--   `ramified-data` p ramified: [(1, v)] with v := v_p(|N a|). Here 𝔭² = (p), so N𝔭^v = p^{v_p(|N a|)} is forced;
--                   no hypothesis is needed for this identity, and it is not proved that 𝔭ʲ is described by v.
-- `norm-product-ideals`: if S is a list of distinct primes covering |N a| and every p ∈ S has a `PrimeData`, then
--   ∏_{p∈S} ∏_{𝔭∣p} N𝔭^{v_𝔭(a)} = |N a|.
-- Proof: p^{Σ f·v} = ∏ (pᶠ)^v, and ∏_{p∈S} p^{v_p|N a|} = |N a| (`Arithmetic.QuadraticIntegerNorm.norm-product`).
-- Reference: Neukirch, Algebraic Number Theory, Ch. I, Prop. 8.2 and §8 (norm of an ideal as the product of N𝔭^{v_𝔭});
-- Lean: openai_math `integralIdeal_norm_eq_valuation_product` (NumberTheory/PrimePackets/LocalModels.lean).
module Arithmetic.QuadraticNormProduct where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_; _+_; _^_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (∣_∣ to ∣_∣ᶻ; _*_ to _*ᶻ_; _-_ to _-ᶻ_)
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Relation.Nullary using (¬_)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base; Primes; budget)
open import Arithmetic.RationalProductFormula using (Covers)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; norm; Regular; w; norm-product)
import Arithmetic.QuadraticSplitPrime as S
import Arithmetic.QuadraticInertPrime as I

-- A prime ideal above p, as (residue degree f, valuation v of a).
record Ideal : Set where
  constructor ideal
  field
    f v : ℕ

-- N𝔭^v = (pᶠ)^v.
local-norm : ℕ → Ideal → ℕ
local-norm p (ideal f v) = (p ^ f) ^ v

ideal-product : ℕ → List Ideal → ℕ
ideal-product p = foldr (λ I acc → local-norm p I * acc) 1

exponent-sum : List Ideal → ℕ
exponent-sum [] = 0
exponent-sum (ideal f v ∷ Is) = f * v + exponent-sum Is

ideal-product-pow : ∀ p Is → ideal-product p Is ≡ p ^ exponent-sum Is
ideal-product-pow p [] = P.refl
ideal-product-pow p (ideal f v ∷ Is) = P.trans (P.cong₂ _*_ (NP.^-*-assoc p f v) (ideal-product-pow p Is))
  (P.sym (NP.^-distribˡ-+-* p (f * v) (exponent-sum Is)))

-- The prime ideals above q = base q − 2 with their valuations of a, and Σ f·v = v_p(|N a|).
record PrimeData (d : ℤ) (q : ℕ) (a : Z[√ d ]) (r : Regular a) : Set where
  field
    ideals : List Ideal
    sum-eq : exponent-sum ideals ≡ w q a r
open PrimeData

split-data : ∀ {d q} (pp : Prime (base q)) (R : S.Root d q) (a : Z[√ d ]) (r : Regular a) → PrimeData d q a r
split-data pp R a r = record
  { ideals = ideal 1 (v⁺ a r) ∷ ideal 1 (v⁻ a r) ∷ []
  ; sum-eq = P.trans (P.cong₂ _+_ (NP.*-identityˡ (v⁺ a r)) (P.trans (NP.+-identityʳ (1 * v⁻ a r)) (NP.*-identityˡ (v⁻ a r)))) (split-product a r) }
  where open S.Valuation pp R using (v⁺; v⁻; split-product)

inert-data : ∀ {d q} (pp : Prime (base q)) (nr : ∀ x → ¬ (+ base q ∣ x *ᶻ x -ᶻ d)) (a : Z[√ d ]) (r : Regular a) →
  PrimeData d q a r
inert-data {d} {q} pp nr a r with I.Inert.inert-valuation pp nr a r
... | k , e , _ = record
  { ideals = ideal 2 k ∷ []
  ; sum-eq = P.trans (NP.+-identityʳ _) (P.trans (P.cong (λ z → k + z) (NP.+-identityʳ k)) (P.sym e)) }

ramified-data : ∀ {d} q (a : Z[√ d ]) (r : Regular a) → PrimeData d q a r
ramified-data q a r = record { ideals = ideal 1 (w q a r) ∷ [] ; sum-eq = P.trans (NP.+-identityʳ _) (NP.*-identityˡ _) }

------------------------------------------------------------------------
-- The global identity

module _ {d : ℤ} (a : Z[√ d ]) (r : Regular a) (D : ∀ q → Prime (base q) → PrimeData d q a r) where

  prod-ideals : ∀ qs → Primes qs → ℕ
  prod-ideals [] [] = 1
  prod-ideals (q ∷ qs) (pq ∷ ps) = ideal-product (base q) (ideals (D q pq)) * prod-ideals qs ps

  prod-ideals-budget : ∀ qs ps → prod-ideals qs ps ≡ budget (λ q → w q a r) qs
  prod-ideals-budget [] [] = P.refl
  prod-ideals-budget (q ∷ qs) (pq ∷ ps) = P.cong₂ _*_
    (P.trans (ideal-product-pow (base q) (ideals (D q pq))) (P.cong (base q ^_) (sum-eq (D q pq))))
    (prod-ideals-budget qs ps)

  -- |N a| = ∏_{p∈S} ∏_{𝔭∣p} N𝔭^{v_𝔭(a)}.
  norm-product-ideals : ∀ qs (ps : Primes qs) → Unique qs → Covers qs ∣ norm a ∣ᶻ → prod-ideals qs ps ≡ ∣ norm a ∣ᶻ
  norm-product-ideals qs ps us cov = P.trans (prod-ideals-budget qs ps) (norm-product a r qs ps us cov)
