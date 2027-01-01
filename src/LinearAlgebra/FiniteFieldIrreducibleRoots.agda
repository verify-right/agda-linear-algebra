{-# OPTIONS --safe --without-K #-}
-- Roots of an irreducible polynomial in an extension field, without an algebraic closure.
--
-- Let f ∈ F_q[X] be monic irreducible of degree d = suc ef and K = F_q[X]/(g) = F_{qⁿ}, n = suc eg,
-- with g irreducible. Write mapP f for the image of f in K[X].
--   * `roots-exactly`: if d ∣ n, mapP f has exactly d roots in K. They are the list
--     α, α^q, …, α^(q^(d−1)) for any root α. The list has no repetition
--     (`FiniteFieldConjugateDistinct.conjugates`), its members are roots
--     (`FiniteFieldConjugates.root-frob^`), and a root outside it would give d + 1 distinct roots of a
--     polynomial of degree d (`roots-bound`), which is impossible.
--     A root exists by `FiniteFieldRootInExtension.root-in-extension`.
--   * `no-roots`: if d ∤ n, mapP f has no root in K. A root gives an embedding F_q[X]/(f) → K
--     (`FiniteFieldEmbedding.embedding`), which forces d ∣ n (`FiniteFieldEmbeddingOnlyIf.only-if`,
--     by counting the q^d elements of the image in a subfield of K).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.14
--   (an irreducible f of degree d has a root α in F_{q^d}, and its roots are α, α^q, …, α^(q^(d−1)));
--   Theorem 2.6 (F_{q^d} ⊆ F_{q^n} iff d ∣ n).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂; _×_)
open import Data.List.Base using (List; _∷_; length; tabulate)
open import Data.List.Properties using (length-tabulate)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬; tabulate⁺)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Data.Fin.Base as F
import Data.Nat.Properties as ℕP
import Data.Nat.Base as ℕ
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldIrreducibleRoots {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (ef : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f ef)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : q ≡ p ^ r)
  where

import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import LinearAlgebra.FiniteFieldEmbedding isFieldF inverseF 1≢0F f ef I g eg J as FE
import LinearAlgebra.FiniteFieldEmbeddingOnlyIf isFieldF inverseF 1≢0F f ef I g eg J as OI
import LinearAlgebra.FiniteFieldRootInExtension isFieldF inverseF 1≢0F f ef I g eg J as RIE
import LinearAlgebra.FiniteFieldConjugates isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as CJ
import LinearAlgebra.FiniteFieldConjugateDistinct isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as CD
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open import LinearAlgebra.FiniteFieldSubfield isFieldF inverseF 1≢0F g eg J using (frob^)
open TowerExtension g eg J using (multF)
import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF as MF
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import Algebra.Polynomial.Base TG.isField as PK
open import Data.List.Membership.DecPropositional {A = TG.K} _≟_ using (_∈?_)
import Algebra.Polynomial.Degree TG.isField _≟_ as DK
import Algebra.Polynomial.Roots TG.isField _≟_ as RT
open import LinearAlgebra.FieldIntegral TG.isField TG.inverse using (integral)

private
  module D = RT.Domain TG.nontrivial integral

IsRoot : TG.K → Set
IsRoot α = PK.eval (BC.mapP f) α ≡ TG.0K

-- A duplicate-free list of d roots contains every root (stated for a variable list L, so that no
-- computed list is unfolded).
too-many : (L : List TG.K) → AllPairs _≢_ L → All IsRoot L → length L ≡ suc ef → ∀ β → IsRoot β → β ∉ L → ⊥
too-many L distinct all-roots len β rβ β∉L = ℕP.1+n≰n (subst (λ k → suc k ℕ.≤ suc ef) len bound)
  where
  degf : DK.Degree (BC.mapP f) (suc ef)
  degf = BC.map-degree (MF.Irreducible.f-degree I)
  dist′ : AllPairs _≢_ (β ∷ L)
  dist′ = ¬Any⇒All¬ L β∉L AP.∷ distinct
  roots′ : All IsRoot (β ∷ L)
  roots′ = rβ All.∷ all-roots
  bound : suc (length L) ℕ.≤ suc ef
  bound = D.roots-bound (β ∷ L) degf dist′ roots′

full-list : (L : List TG.K) → AllPairs _≢_ L → All IsRoot L → length L ≡ suc ef → ∀ β → IsRoot β → β ∈ L
full-list L distinct all-roots len β rβ = decide (β ∈? L)
  where
  decide : Dec (β ∈ L) → β ∈ L
  decide (yes β∈L) = β∈L
  decide (no β∉L) = ⊥-elim (too-many L distinct all-roots len β rβ β∉L)

module _ (char-F : multF p 𝟙 ≡ 𝟘) where

  -- If d ∤ n there is no root in K.
  no-roots : ¬ (suc ef ∣ suc eg) → ∀ α → ¬ IsRoot α
  no-roots ¬d∣n α root = ¬d∣n (OI.only-if p r prime card-F char-F (proj₁ emb) (proj₂ emb))
    where emb = FE.embedding α root

  -- If d ∣ n the roots of mapP f in K are listed once each, and there are d of them.
  roots-exactly : suc ef ∣ suc eg →
    Σ (List TG.K) λ L → AllPairs _≢_ L × All IsRoot L × (∀ β → IsRoot β → β ∈ L) × length L ≡ suc ef
  roots-exactly d∣n = L , distinct , all-roots , complete , len
    where
    root₀ = RIE.root-in-extension (_∣_.quotient d∣n) (_∣_.equality d∣n)
    α = proj₁ root₀
    open CD.ForRoot char-F α (proj₂ root₀) using (conjugates)
    L = tabulate {n = suc ef} (λ i → frob^ (F.toℕ i) α)
    distinct : AllPairs _≢_ L
    distinct = conjugates d∣n char-F
    all-roots : All IsRoot L
    all-roots = tabulate⁺ (λ i → CJ.root-frob^ char-F (F.toℕ i) α (proj₂ root₀))
    len : length L ≡ suc ef
    len = length-tabulate {n = suc ef} (λ i → frob^ (F.toℕ i) α)
    complete : ∀ β → IsRoot β → β ∈ L
    complete = full-list L distinct all-roots len
