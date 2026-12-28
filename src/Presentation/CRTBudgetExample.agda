{-# OPTIONS --safe --without-K #-}
-- CRT resource certificate for the moduli 3, 5, 7.
--
-- M = 105, three terms, residues and multipliers bounded by B = 7. The canonical answer is a residue
-- modulo 105, so its certificate is 105; the sum actually computed carries the certificate
-- 3 · (7 · (105 · 7)) = 15435, larger by the factor k·B² = 147. The computed value below, 23, is the
-- solution of x ≡ 2 (mod 3), x ≡ 3 (mod 5), x ≡ 2 (mod 7) before reduction modulo 105.
module Presentation.CRTBudgetExample where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CRTBudget using (prod; Term; recon; value)

moduli : List ℕ
moduli = 3 ∷ 5 ∷ 7 ∷ []

M : ℕ
M = prod moduli

modulus : M ≡ 105
modulus = refl

-- Cofactors 35, 21, 15 with inverses 2, 1, 1 modulo 3, 5, 7; residues 2, 3, 2.
terms : List Term
terms = (+ 2 , + 35 , + 2) ∷ (+ 3 , + 21 , + 1) ∷ (+ 2 , + 15 , + 1) ∷ []

-- 2·35·2 + 3·21·1 + 2·15·1 = 140 + 63 + 30 = 233 ≡ 23 (mod 105).
reconstructed : recon terms ≡ + 233
reconstructed = refl

count : length terms ≡ 3
count = refl

-- The intermediate certificate, k · B · (M · B) with B = 7.
intermediate-bound : 3 ℕ.* (7 ℕ.* (105 ℕ.* 7)) ≡ 15435
intermediate-bound = refl
