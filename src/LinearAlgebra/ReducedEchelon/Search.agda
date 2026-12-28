{-# OPTIONS --safe --without-K #-}
-- Finding the reduced echelon matrix of a row space inside the enumeration `Enumeration.all`.
--
-- `Same X E` says that X and row E have the same row space (mutual `Factors`). It is decidable (rank of the stacked
-- matrix, `RankSubspace.rank-equality⇔factors`), and by `ReducedEchelon.unique` at most one E : RREF n k satisfies it
-- (`same-unique`). Since `all n k` lists every shape, `find` returns that E whenever it exists (`find-same`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ReducedEchelon.Search {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Product.Properties using (,-injectiveʳ-UIP)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Any as Any
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (map′)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor; factor-kernel)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (rank-equality⇔factors)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (RREF; row; unique)
import Probability.Finite as PF
open import LinearAlgebra.ReducedEchelon.Enumeration (Fin q) (PF.fin q) using (all; _≟R_; once-all)
open import Probability.Finite using (count-present)
open import Relation.Binary.PropositionalEquality using (cong)
open import Data.Nat.Properties using (≡-irrelevant)

-- Equal row spaces force equal reduced echelon matrices.
rref≡ : ∀ {n k} (E F : RREF n k) → Factors (row E) (row F) → Factors (row F) (row E) → E ≡ F
rref≡ E F h g = ,-injectiveʳ-UIP ≡-irrelevant (unique E F (λ i → proj₁ h i , proj₂ h i) (λ i → proj₁ g i , proj₂ g i))

Same : ∀ {a n k} → Matrix a n → RREF n k → Set
Same X E = Factors X (row E) × Factors (row E) X

factors? : ∀ {a b n} (G : Matrix a n) (S : Matrix b n) → Dec (Factors G S)
factors? G S = map′ (Equivalence.to (rank-equality⇔factors S G)) (Equivalence.from (rank-equality⇔factors S G))
  (Solve.rank (vcat S G) NP.≟ Solve.rank S)

same? : ∀ {a n k} (X : Matrix a n) (E : RREF n k) → Dec (Same X E)
same? X E with factors? X (row E) | factors? (row E) X
... | yes a | yes b = yes (a , b)
... | no ¬a | _ = no (λ s → ¬a (proj₁ s))
... | _ | no ¬b = no (λ s → ¬b (proj₂ s))

-- Factors is transitive (via kernel inclusion).
factors-trans : ∀ {a b c n} {G : Matrix a n} {S : Matrix b n} {T : Matrix c n} → Factors G S → Factors S T → Factors G T
factors-trans {G = G} {S = S} {T = T} f g = factor T G (λ v k → factor-kernel S G f v (factor-kernel T S g v k))

-- At most one E has the row space of X.
same-unique : ∀ {a n k} (X : Matrix a n) (E F : RREF n k) → Same X E → Same X F → E ≡ F
same-unique X E F (xe , ex) (xf , fx) = rref≡ E F (factors-trans ex xf) (factors-trans fx xe)

member : ∀ {n k} (E : RREF n k) → Any (E ≡_) (all n k)
member {n} {k} E = count-present (λ y → E ≟R y) (all n k) (once-all n k E)
  where open import Relation.Binary.PropositionalEquality using (_≡_)

-- The first E in a list with the row space of X (or a default).
findIn : ∀ {a n k} → List (RREF n k) → RREF n k → Matrix a n → RREF n k
findIn [] d X = d
findIn (E ∷ Es) d X with same? X E
... | yes _ = E
... | no _ = findIn Es d X

findIn-same : ∀ {a n k} (Es : List (RREF n k)) (d : RREF n k) (X : Matrix a n) → Any (Same X) Es → Same X (findIn Es d X)
findIn-same (E ∷ Es) d X any with same? X E
... | yes s = s
... | no ¬s with any
...   | Any.here s = ⊥-elim (¬s s)
...   | Any.there rest = findIn-same Es d X rest

find : ∀ {a n k} → RREF n k → Matrix a n → RREF n k
find {n = n} {k} d X = findIn (all n k) d X

find-same : ∀ {a n k} (d : RREF n k) (X : Matrix a n) (E : RREF n k) → Same X E → Same X (find d X)
find-same {n = n} {k} d X E s = findIn-same (all n k) d X (Any.map (λ {E′} e → subst (Same X) e s) (member E))

-- If E has the row space of X, find returns E.
find≡ : ∀ {a n k} (d : RREF n k) (X : Matrix a n) (E : RREF n k) → Same X E → find d X ≡ E
find≡ d X E s = same-unique X (find d X) E (find-same d X E s) s
