{-# OPTIONS --safe --without-K #-}
-- Row-space containment over a finite field, measured by rank:
--   Factors G S  (rows of G are combinations of rows of S)  ⇔  rank [S;G] ≤ rank S  (⇔ rank [S;G] = rank S).
-- ⇒ by `RankMono.nullity-mono`; ⇐ by `RankStrict.factors-or-drop` and rank + nullity = n.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankSubspace {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; _<_)
open import Data.Nat.Properties using (+-cancelʳ-≤; +-monoʳ-≤; ≤-trans; ≤-reflexive; <-irrefl; +-mono-≤-<; ≤-antisym)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; trans; subst)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; dot; module Solve)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField }) using (0#)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor-kernel)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import Matrix.Concat using (vcat; vcat-top; vcat-bottom; vcat-elim)
open import LinearAlgebra.RankStrict isField inverse nontrivial using (factors-or-drop)

stack-kernel : ∀ {a b n} (U : Matrix a n) (V : Matrix b n) v →
  Kernel (vcat U V) v ⇔ (Kernel U v × Kernel V v)
stack-kernel {a} {b} U V v = mk⇔
  (λ k → (λ x → subst (λ r → dot r v ≡ 0#) (vcat-top U V x) (k (x Fin.↑ˡ b)))
       , (λ y → subst (λ r → dot r v ≡ 0#) (vcat-bottom U V y) (k (a Fin.↑ʳ y))))
  (λ (ku , kv) → vcat-elim (λ r → dot r v ≡ 0#) U V ku kv)

-- Row-space containment ⇔ rank does not grow when G is stacked under S.
factors⇒rank : ∀ {r p n} (S : Matrix r n) (G : Matrix p n) → Factors G S → Solve.rank (vcat S G) ≤ Solve.rank S
factors⇒rank S G F = +-cancelʳ-≤ (Solve.nullity S) (Solve.rank (vcat S G)) (Solve.rank S)
  (≤-trans (+-monoʳ-≤ (Solve.rank (vcat S G)) (nullity-mono S (vcat S G) inc))
           (≤-reflexive (trans (Solve.rank-nullity (vcat S G)) (sym (Solve.rank-nullity S)))))
  where inc : ∀ v → Kernel S v → Kernel (vcat S G) v
        inc v ks = Equivalence.from (stack-kernel S G v) (ks , factor-kernel S G F v ks)

rank⇒factors : ∀ {r p n} (S : Matrix r n) (G : Matrix p n) → Solve.rank (vcat S G) ≤ Solve.rank S → Factors G S
rank⇒factors S G le with factors-or-drop S G (vcat S G) (λ v k → Equivalence.to (stack-kernel S G v) k)
                              (λ v ks kg → Equivalence.from (stack-kernel S G v) (ks , kg))
... | inj₁ F = F
... | inj₂ lt = ⊥-elim (<-irrefl (trans (Solve.rank-nullity (vcat S G)) (sym (Solve.rank-nullity S))) (+-mono-≤-< le lt))

-- Stacking cannot decrease rank, so the containment test is an equality.
rank-equality⇔factors : ∀ {r p n} (S : Matrix r n) (G : Matrix p n) →
  (Solve.rank (vcat S G) ≡ Solve.rank S) ⇔ Factors G S
rank-equality⇔factors S G = mk⇔ (λ eq → rank⇒factors S G (≤-reflexive eq))
  (λ F → ≤-antisym (factors⇒rank S G F) rank-inclusion)
  where
  rank-inclusion : Solve.rank S ≤ Solve.rank (vcat S G)
  rank-inclusion = +-cancelʳ-≤ (Solve.nullity (vcat S G)) (Solve.rank S) (Solve.rank (vcat S G))
    (≤-trans (+-monoʳ-≤ (Solve.rank S)
      (nullity-mono (vcat S G) S (λ v k → proj₁ (Equivalence.to (stack-kernel S G v) k))))
      (≤-reflexive (trans (Solve.rank-nullity S) (sym (Solve.rank-nullity (vcat S G))))))
