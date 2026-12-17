{-# OPTIONS --safe --without-K #-}
-- Rank of a restricted Kronecker-type term over a finite field 𝔽_q.
-- Rows and columns are pairs (i,j) and (k,l) with i,k among r labels and j,l among d labels,
-- encoded by `remQuot`. For C : r × d and D : d × r the matrix
--   T((i,j),(k,l)) = C(i,l)·D(j,k)
-- equals ∑_{c<r} X_c·Y_c with X_c((i,j),k′) = δ(i,c)·D(j,k′) and Y_c(k′,(k,l)) = δ(k′,k)·C(c,l),
-- so `rank-terms` gives rank T ≤ r·r (`restricted-rank`). With v such terms and a first bank
-- of rank ≤ m, `RankSum.rank-banks` gives the bound m + v·r² for one field restricted to r labels
-- (Feng, *The cost of sharing information*, §14.2, arXiv:2612.21913v1).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RestrictedKronecker {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (zero; suc; _*_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Fin.Base as Fin using (remQuot)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; dot; module Solve)
open CommutativeRing Field using (*-assoc; *-comm) renaming (_*_ to _·_; _+_ to _⊞_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankSum isField inverse nontrivial using (terms; rank-terms)

private
  swap-mid : ∀ p q s t → (p · q) · (s · t) ≡ (p · t) · (q · s)
  swap-mid p q s t = trans (*-assoc p q (s · t)) (trans (cong (p ·_) (trans (cong (q ·_) (*-comm s t))
    (trans (sym (*-assoc q t s)) (trans (cong (_· s) (*-comm q t)) (*-assoc t q s)))))
    (sym (*-assoc p t (q · s))))

  -- An entry of ∑_c X_c·Y_c is the sum of the entries.
  terms-entry : ∀ {v a k b} (X : Fin v → Matrix a k) (Y : Fin v → Matrix k b) i j →
    terms X Y i j ≡ sum (λ c → (X c ∙ Y c) i j)
  terms-entry {zero} X Y i j = refl
  terms-entry {suc v} X Y i j = cong ((X Fin.zero ∙ Y Fin.zero) i j ⊞_) (terms-entry (λ c → X (Fin.suc c)) (λ c → Y (Fin.suc c)) i j)

module _ {r d : ℕ} (C : Matrix r d) (D : Matrix d r) where
  private
    fst : Fin (r * d) → Fin r
    fst a = proj₁ (remQuot {r} d a)
    snd : Fin (r * d) → Fin d
    snd a = proj₂ (remQuot {r} d a)

  T : Matrix (r * d) (r * d)
  T a b = C (fst a) (snd b) · D (snd a) (fst b)

  X : Fin r → Matrix (r * d) r
  X c a k′ = Id r (fst a) c · D (snd a) k′

  Y : Fin r → Matrix r (r * d)
  Y c k′ b = Id r k′ (fst b) · C c (snd b)

  private
    product : ∀ c a b → (X c ∙ Y c) a b ≡ Id r (fst a) c · (C c (snd b) · D (snd a) (fst b))
    product c a b = trans (sum-cong-≋ (λ k′ → swap-mid (Id r (fst a) c) (D (snd a) k′) (Id r k′ (fst b)) (C c (snd b))))
      (trans (sym (*-distribˡ-sum (Id r (fst a) c · C c (snd b)) (λ k′ → D (snd a) k′ · Id r k′ (fst b))))
      (trans (cong (Id r (fst a) c · C c (snd b) ·_) (dot-col (D (snd a)) (fst b)))
      (*-assoc (Id r (fst a) c) (C c (snd b)) (D (snd a) (fst b)))))

  split : ∀ a b → T a b ≡ terms X Y a b
  split a b = sym (trans (terms-entry X Y a b) (trans (sum-cong-≋ (λ c → product c a b)) (dot-row (fst a) (λ c → C c (snd b) · D (snd a) (fst b)))))

  restricted-rank : Solve.rank T ≤ r * r
  restricted-rank = ≤-trans (≤-reflexive (rank-cong split)) (rank-terms X Y)
