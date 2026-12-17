{-# OPTIONS --safe --without-K #-}
-- The leg of a row space under an entrywise map σ (e.g. a Frobenius x ↦ x^p of 𝔽_q):
--   leg(S) = rank [S; σS] − rank S = dim(S + σS) − dim S, stated additively as rank [S; σS].
--   * `stable⇔leg-zero`: rank [S; σS] ≤ rank S  ⇔  every row of σS is a combination of rows of S,
--     i.e. the row space of S is σ-stable. This is `RankRelative.rel-zero` at A = σS, B = S.
--   * `leg-bound`: rank [S; σS] ≤ rank S + rank σS (`RankSum.rank-stack`).
--   * `closure-stable`: if σ^(f+1) = id, the stack S̄ of σ^k S for k ≤ f is σ-stable, since σ maps
--     block k to block k+1 and block f to block 0. Its row space contains S (block 0).
-- σ is any function on the field; ring-automorphism laws are not needed for these statements.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusLeg {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_; _≤_)
open import Data.Fin.Properties using (_≟_)
open import Function.Bundles using (_⇔_)
open import Data.Nat.Base as N using (zero; suc; _*_)
open import Data.Fin.Base as Fin using (toℕ; fromℕ; lower₁; remQuot; combine)
open import Data.Fin.Properties using (toℕ-fromℕ; toℕ-lower₁; remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; comb)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.RankRelative isField inverse nontrivial using (rel-zero)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-stack)

module _ (σ : Fin q → Fin q) where
  conj : ∀ {a n} → Matrix a n → Matrix a n
  conj S i j = σ (S i j)

  stable⇔leg-zero : ∀ {a n} (S : Matrix a n) → (Solve.rank (stackM S (conj S)) ≤ Solve.rank S) ⇔ Factors (conj S) S
  stable⇔leg-zero S = rel-zero (conj S) S

  leg-bound : ∀ {a n} (S : Matrix a n) → Solve.rank (stackM S (conj S)) ≤ Solve.rank S + Solve.rank (conj S)
  leg-bound S = rank-stack S (conj S)

  pow : ℕ → Fin q → Fin q
  pow zero x = x
  pow (suc k) x = σ (pow k x)

  -- Next block index, cyclically.
  next : ∀ {f} → Fin (suc f) → Fin (suc f)
  next {f} k with k Data.Fin.Properties.≟ fromℕ f
    where import Data.Fin.Properties
  ... | yes _ = Fin.zero
  ... | no ne = Fin.suc (lower₁ k λ e → ne (Data.Fin.Properties.toℕ-injective (trans (sym e) (sym (toℕ-fromℕ f)))))
    where import Data.Fin.Properties

  module Closure {f : ℕ} (period : ∀ x → pow (suc f) x ≡ x) where
    pow-next : ∀ (k : Fin (suc f)) x → pow (toℕ (next k)) x ≡ pow (suc (toℕ k)) x
    pow-next k x with k Data.Fin.Properties.≟ fromℕ f
      where import Data.Fin.Properties
    ... | yes refl = trans (sym (period x)) (cong (λ m → pow (suc m) x) (sym (toℕ-fromℕ f)))
    ... | no ne = cong (λ m → pow (suc m) x) (toℕ-lower₁ k _)

    closure : ∀ {a n} → Matrix a n → Matrix (suc f * a) n
    closure {a} S t j = pow (toℕ (proj₁ (remQuot {suc f} a t))) (S (proj₂ (remQuot {suc f} a t)) j)

    closure-stable : ∀ {a n} (S : Matrix a n) → Factors (conj (closure S)) (closure S)
    closure-stable {a} S = F , eq
      where
      F : Matrix (suc f * a) (suc f * a)
      F t = Id (suc f * a) (combine (next (proj₁ (remQuot {suc f} a t))) (proj₂ (remQuot {suc f} a t)))
      eq : ∀ t j → conj (closure S) t j ≡ comb (F t) (closure S) j
      eq t j = sym (trans (dot-row _ (λ u → closure S u j))
        (trans (cong (λ p → pow (toℕ (proj₁ p)) (S (proj₂ p) j)) (remQuot-combine {k = a} (next k) i))
          (pow-next k (S i j))))
        where
        k = proj₁ (remQuot {suc f} a t)
        i = proj₂ (remQuot {suc f} a t)
