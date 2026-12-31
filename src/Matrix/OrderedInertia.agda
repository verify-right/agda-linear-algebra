{-# OPTIONS --safe --without-K #-}
-- Sylvester's law of inertia for symmetric matrices over a discrete ordered
-- field.
--   n₊ d, n₋ d, n₀ d : the numbers of positive, negative and zero weights
--   counts           : n₊ d + n₋ d + n₀ d = n
--   positive-bound   : for G = L·diag(d)·Lᵀ with L invertible and any
--   negative-bound     G = L′·diag(d′)·L′ᵀ (L′ of any shape), n₊ d ≤ n₊ d′, n₋ d ≤ n₋ d′
--   sylvester        : two decompositions with L invertible have equal counts
--   inertia          : the counts of `Matrix.OrderedSignedLDL.signed`
--   inertia-congruent : E·F = I = F·E implies inertia (E G Eᵀ) = inertia G
-- Proof of the bound: if n₊ d′ < n₊ d, the fewer than n linear conditions
--   (xᵀL)ⱼ = 0 for dⱼ ≤ 0,   (xᵀL′)ⱼ = 0 for d′ⱼ > 0
-- have a solution x ≠ 0, and then xᵀGx is both positive and nonpositive.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, Theorem 4.5.8.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)

module Matrix.OrderedInertia (K : DiscreteOrderedField) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕₚ
open import Data.Nat.Solver using () renaming (module +-*-Solver to ℕSolver)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (any?)
open import Data.Integer.Base using () renaming (+_ to ℤ+)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length; lookup; allFin)
open import Data.List.Properties using (length-++; length-map; length-tabulate; filter-≐)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-allFin)
open import Data.List.Relation.Unary.Any using (index)
open import Data.List.Relation.Unary.Any.Properties using (lookup-index)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no; ¬?)
open import Relation.Unary using (Decidable)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Matrix.Base (CommutativeRing.semiring commutativeRing) using (sum; sum-cong-≋; sum-zero; I; delta-left; *-distribˡ-sum; _·_; _≋_)
import Matrix.Dependence
open import Matrix.OrderedSymmetricFormDiagonal K
open import Matrix.OrderedSignedLDLDecision K using (Mat)
open import Matrix.OrderedSignedLDL K
open ≡-Reasoning
open ℕSolver using () renaming (solve to ℕ-solve; _:+_ to _ℕ:+_; _:=_ to _ℕ:=_)

private
  variable n m k : ℕ

  module Dep = Matrix.Dependence commutativeRing (_≟ 0#) inverse 1≢0

n₊ n₋ n₀ : (Fin n → Carrier) → ℕ
n₊ d = length (filter (λ j → 0# <? d j) (allFin _))
n₋ d = length (filter (λ j → d j <? 0#) (allFin _))
n₀ d = length (filter (λ j → d j ≟ 0#) (allFin _))

private
  split : ∀ {A : Set} {P : A → Set} (P? : Decidable P) xs →
    length (filter P? xs) ℕ.+ length (filter (λ x → ¬? (P? x)) xs) ≡ length xs
  split P? [] = refl
  split P? (x ∷ xs) with P? x
  ... | yes _ = cong suc (split P? xs)
  ... | no _ = trans (ℕₚ.+-suc _ _) (cong suc (split P? xs))

  indicator : ∀ {A : Set} → Dec A → ℕ
  indicator (yes _) = 1
  indicator (no _) = 0

  length-filter-∷ : ∀ {A : Set} {P : A → Set} (P? : Decidable P) x xs →
    length (filter P? (x ∷ xs)) ≡ indicator (P? x) ℕ.+ length (filter P? xs)
  length-filter-∷ P? x xs with P? x
  ... | yes _ = refl
  ... | no _ = refl

  one-sign : ∀ q → indicator (0# <? q) ℕ.+ indicator (q <? 0#) ℕ.+ indicator (q ≟ 0#) ≡ 1
  one-sign q with 0# <? q | q <? 0# | q ≟ 0#
  ... | yes p | yes r | _     = ⊥-elim (<-asym p r)
  ... | yes p | no _  | yes e = ⊥-elim (<-irrefl (sym e) p)
  ... | no _  | yes r | yes e = ⊥-elim (<-irrefl e r)
  ... | yes _ | no _  | no _  = refl
  ... | no _  | yes _ | no _  = refl
  ... | no _  | no _  | yes _ = refl
  ... | no p  | no r  | no e with <-cmp q 0#
  ...   | tri< lt _ _ = ⊥-elim (r lt)
  ...   | tri≈ _ eq _ = ⊥-elim (e eq)
  ...   | tri> _ _ gt = ⊥-elim (p gt)

  trichotomy : (d : Fin n → Carrier) → ∀ js →
    length (filter (λ j → 0# <? d j) js) ℕ.+ length (filter (λ j → d j <? 0#) js)
      ℕ.+ length (filter (λ j → d j ≟ 0#) js) ≡ length js
  trichotomy d [] = refl
  trichotomy d (j ∷ js) = trans
    (cong₂ ℕ._+_ (cong₂ ℕ._+_ (length-filter-∷ (λ j → 0# <? d j) j js) (length-filter-∷ (λ j → d j <? 0#) j js))
      (length-filter-∷ (λ j → d j ≟ 0#) j js))
    (trans (ℕ-solve 6 (λ a x b y c z → a ℕ:+ x ℕ:+ (b ℕ:+ y) ℕ:+ (c ℕ:+ z) ℕ:= a ℕ:+ b ℕ:+ c ℕ:+ (x ℕ:+ y ℕ:+ z)) refl
              (indicator (0# <? d j)) _ (indicator (d j <? 0#)) _ (indicator (d j ≟ 0#)) _)
      (cong₂ ℕ._+_ (one-sign (d j)) (trichotomy d js)))

counts : (d : Fin n → Carrier) → n₊ d ℕ.+ n₋ d ℕ.+ n₀ d ≡ n
counts {n} d = trans (trichotomy d (allFin n)) (length-tabulate (λ j → j))

private
  sum-nonneg : ∀ k (f : Fin k → Carrier) → (∀ i → 0# ≤ f i) → 0# ≤ sum f
  sum-nonneg zero f h = ≤-refl
  sum-nonneg (suc k) f h = subst (_≤ sum f) (+-identityˡ 0#)
    (+-mono (h fzero) (sum-nonneg k (λ i → f (fsuc i)) (λ i → h (fsuc i))))

  sum-positive : ∀ k (f : Fin k → Carrier) → (∀ i → 0# ≤ f i) → ∀ i → 0# < f i → 0# < sum f
  sum-positive (suc k) f h fzero p = subst (_< sum f) (+-identityˡ 0#)
    (+-mono-<-≤ p (sum-nonneg k (λ i → f (fsuc i)) (λ i → h (fsuc i))))
  sum-positive (suc k) f h (fsuc i) p = subst (_< sum f) (+-identityˡ 0#)
    (+-mono-≤-< (h fzero) (sum-positive k (λ i → f (fsuc i)) (λ i → h (fsuc i)) i p))

  -- The term of weight w at coordinate c.
  term-rearrange : ∀ c w → c * c * w ≡ c * (w * c)
  term-rearrange c w = trans (*-assoc c c w) (cong (c *_) (*-comm c w))

  term-zero : ∀ c w → c ≡ 0# → c * (w * c) ≡ 0#
  term-zero c w e = trans (cong (_* (w * c)) e) (zeroˡ (w * c))

  term-nonneg : ∀ c w → (¬ 0# < w → c ≡ 0#) → 0# ≤ c * (w * c)
  term-nonneg c w vanish with 0# <? w
  ... | yes p = subst (0# ≤_) (term-rearrange c w) (*-nonneg (square-nonneg c) (<⇒≤ p))
  ... | no ¬p = ≤-reflexive (sym (term-zero c w (vanish ¬p)))

  term-nonpos : ∀ c w → (0# < w → c ≡ 0#) → c * (w * c) ≤ 0#
  term-nonpos c w vanish with 0# <? w
  ... | yes p = ≤-reflexive (term-zero c w (vanish p))
  ... | no ¬p = subst (_≤ 0#) (term-rearrange c w) (*-nonpos (square-nonneg c) (≮⇒≥ ¬p))

------------------------------------------------------------------------
-- Vectors with prescribed vanishing coordinates.

-- Fewer than k coordinate conditions on the span of k vectors have a
-- nonzero solution.
solve-conditions : (L : Fin n → Fin m → Carrier) (V : Fin k → Fin n → Carrier) (js : List (Fin m)) →
  length js ℕ.< k → ∃ λ c → (∃ λ t → c t ≢ 0#) × (∀ {j} → j ∈ js → coord L (coord V c) j ≡ 0#)
solve-conditions {k = k} L V js few
  with Dep.dependent (λ t i → lookup (map condition js) i t) (subst (ℕ._< k) (sym (length-map condition js)) few)
  where
  condition : _ → Fin k → Carrier
  condition j t = coord L (V t) j
... | c , nonzero , dep = c , nonzero , λ {j} j∈ →
  let c∈ = ∈-map⁺ (λ j t → coord L (V t) j) j∈
  in trans (dot-assoc c V (λ i → L i j)) (trans (cong (dot c) (lookup-index c∈)) (dep (index c∈)))

-- Independence: only the zero combination of the rows of V vanishes.
Independent : (Fin k → Fin n → Carrier) → Set
Independent V = ∀ c → (∀ i → coord V c i ≡ 0#) → ∀ t → c t ≡ 0#

nonzero-entry : (x : Fin n → Carrier) → ¬ (∀ i → x i ≡ 0#) → ∃ λ i → x i ≢ 0#
nonzero-entry x ne with any? (λ i → ¬? (x i ≟ 0#))
... | yes w = w
... | no none = ⊥-elim (ne zero-at)
  where
  zero-at : ∀ i → x i ≡ 0#
  zero-at i with x i ≟ 0#
  ... | yes e = e
  ... | no ne′ = ⊥-elim (none (i , ne′))

module _ {G : Mat n} {L : Fin n → Fin m → Carrier} {d : Fin m → Carrier} (f : Factors G L d) where

  form-nonpos : ∀ x → (∀ j → 0# < d j → coord L x j ≡ 0#) → form G x ≤ 0#
  form-nonpos x vanish = subst (_≤ 0#) (sym (diagonal-bil {L = L} {d} f x x))
    (sum-nonpos m _ (λ j → term-nonpos (coord L x j) (d j) (vanish j)))

  form-positive : ∀ x → (∀ j → ¬ 0# < d j → coord L x j ≡ 0#) → (∃ λ j → coord L x j ≢ 0#) → 0# < form G x
  form-positive x vanish (j , ne) with 0# <? d j
  ... | no ¬p = ⊥-elim (ne (vanish j ¬p))
  ... | yes p = subst (0# <_) (sym (diagonal-bil {L = L} {d} f x x))
    (sum-positive m _ (λ j → term-nonneg (coord L x j) (d j) (vanish j)) j
      (subst (0# <_) (term-rearrange (coord L x j) (d j)) (*-pos (square-pos ne) p)))

positive-indices other-indices : (Fin m → Carrier) → List (Fin m)
positive-indices d = filter (λ j → 0# <? d j) (allFin _)
other-indices d = filter (λ j → ¬? (0# <? d j)) (allFin _)

length-other : (d : Fin m → Carrier) → length (other-indices d) ℕ.+ n₊ d ≡ m
length-other d = trans (ℕₚ.+-comm (length (other-indices d)) (n₊ d))
  (trans (split (λ j → 0# <? d j) (allFin _)) (length-tabulate (λ j → j)))

∈-positive-indices : (d : Fin m → Carrier) → ∀ {j} → 0# < d j → j ∈ positive-indices d
∈-positive-indices d {j} p = ∈-filter⁺ (λ j → 0# <? d j) (∈-allFin j) p

∈-other-indices : (d : Fin m → Carrier) → ∀ {j} → ¬ 0# < d j → j ∈ other-indices d
∈-other-indices d {j} ¬p = ∈-filter⁺ (λ j → ¬? (0# <? d j)) (∈-allFin j) ¬p

-- x = (xᵀL)·M, so x vanishes when all its coordinates in L do.
coord-reflects-zero : {G : Mat n} (S : Signed G) (x : Fin n → Carrier) →
  (∀ j → coord (Signed.L S) x j ≡ 0#) → ∀ i → x i ≡ 0#
coord-reflects-zero {n} S x zero-at i₀ = begin
  x i₀                                   ≡⟨ sym (delta-left i₀ x) ⟩
  sum (λ j → I i₀ j * x j)               ≡⟨ sum-cong-≋ {n} (λ j → trans (cong (_* x j) (I-sym i₀ j)) (*-comm (I j i₀) (x j))) ⟩
  dot x (λ j → I j i₀)                   ≡⟨ dot-congʳ x (λ j → sym (right-inverse j i₀)) ⟩
  dot x (λ j → dot (L j) (λ k → M k i₀)) ≡⟨ sym (dot-assoc x L (λ k → M k i₀)) ⟩
  dot (coord L x) (λ k → M k i₀)         ≡⟨ sum-cong-≋ {n} (λ k → trans (cong (_* M k i₀) (zero-at k)) (zeroˡ (M k i₀))) ⟩
  sum {n} (λ _ → 0#)                     ≡⟨ sum-zero n ⟩
  0#                                     ∎
  where open Signed S

module _ {G : Mat n} (S : Signed G) where
  open Signed S

  positive-bound : (L′ : Fin n → Fin m → Carrier) (d′ : Fin m → Carrier) → Factors G L′ d′ → n₊ d ℕ.≤ n₊ d′
  positive-bound {m} L′ d′ f′ with n₊ d ℕₚ.≤? n₊ d′
  ... | yes le = le
  ... | no gt = ⊥-elim contradiction
    where
    column : Fin n → Fin n → Carrier
    column j i = L i j
    column′ : Fin m → Fin n → Carrier
    column′ j i = L′ i j
    others = other-indices d
    chosen′ = positive-indices d′
    conditions : List (Fin n → Carrier)
    conditions = map column others ++ map column′ chosen′

    few : length conditions ℕ.< n
    few = subst (ℕ._< n) (sym (trans (length-++ (map column others))
            (cong₂ ℕ._+_ (length-map column others) (length-map column′ chosen′))))
          (ℕₚ.<-≤-trans (ℕₚ.+-monoʳ-< (length others) (ℕₚ.≰⇒> gt)) (ℕₚ.≤-reflexive (length-other d)))

    contradiction : ⊥
    contradiction with Dep.dependent (λ i k → lookup conditions k i) few
    ... | x , (i₀ , x≢0) , dep = form>0 form≤0
      where
      orthogonal : ∀ {c} → c ∈ conditions → dot x c ≡ 0#
      orthogonal c∈ = trans (cong (dot x) (lookup-index c∈)) (dep (index c∈))
      vanish : ∀ j → ¬ 0# < d j → coord L x j ≡ 0#
      vanish j ¬p = orthogonal (∈-++⁺ˡ (∈-map⁺ column (∈-other-indices d ¬p)))
      form>0 : 0# < form G x
      form>0 = form-positive {L = L} {d} factors x vanish
        (nonzero-entry (coord L x) (λ z → x≢0 (coord-reflects-zero S x z i₀)))
      form≤0 : form G x ≤ 0#
      form≤0 = form-nonpos {L = L′} {d′} f′ x
        (λ j p → orthogonal (∈-++⁺ʳ (map column others) (∈-map⁺ column′ (∈-positive-indices d′ p))))

------------------------------------------------------------------------
-- Negative weights: apply the bound to −G.

negate : Mat n → Mat n
negate G i k = - G i k

private
  negate-factors : {G : Mat n} {L : Fin n → Fin m → Carrier} {d : Fin m → Carrier} → Factors G L d →
    Factors (negate G) L (λ j → - d j)
  negate-factors {m = m} {G} {L} {d} f i k = trans (cong -_ (f i k)) (sym (begin
    sum (λ j → L i j * - d j * L k j)      ≡⟨ sum-cong-≋ {m} (λ j → solve 3 (λ p q r → p :* :- q :* r := (:- con (ℤ+ 1)) :* (p :* q :* r)) refl (L i j) (d j) (L k j)) ⟩
    sum (λ j → - 1# * (L i j * d j * L k j)) ≡⟨ sym (*-distribˡ-sum {m} (- 1#) (λ j → L i j * d j * L k j)) ⟩
    - 1# * sum (λ j → L i j * d j * L k j)   ≡⟨ solve 1 (λ x → (:- con (ℤ+ 1)) :* x := :- x) refl _ ⟩
    - sum (λ j → L i j * d j * L k j)         ∎))

negated : {G : Mat n} → Signed G → Signed (negate G)
negated S = record
  { L = L ; M = M ; d = λ j → - d j ; factors = negate-factors {L = L} {d} factors
  ; right-inverse = right-inverse ; left-inverse = left-inverse }
  where open Signed S

n₋-negated : (d : Fin n → Carrier) → n₋ d ≡ n₊ (λ j → - d j)
n₋-negated d = cong length (filter-≐ (λ j → d j <? 0#) (λ j → 0# <? - d j)
  ( (λ lt le → lt (subst₂ _≤_ neg-0 (neg-neg _) (neg-antimono le)))
  , (λ lt le → lt (subst (- _ ≤_) neg-0 (neg-antimono le)))) (allFin _))

negative-bound : {G : Mat n} (S : Signed G) (L′ : Fin n → Fin m → Carrier) (d′ : Fin m → Carrier) → Factors G L′ d′ →
  n₋ (Signed.d S) ℕ.≤ n₋ d′
negative-bound S L′ d′ f′ = subst₂ ℕ._≤_ (sym (n₋-negated (Signed.d S))) (sym (n₋-negated d′))
  (positive-bound (negated S) L′ (λ j → - d′ j) (negate-factors {L = L′} {d′} f′))

------------------------------------------------------------------------
-- Sylvester's law of inertia.

Inertia : Set
Inertia = ℕ × ℕ × ℕ

count : (Fin n → Carrier) → Inertia
count d = n₊ d , n₋ d , n₀ d

sylvester : {G : Mat n} (S T : Signed G) → count (Signed.d S) ≡ count (Signed.d T)
sylvester {n} S T = cong₂ _,_ positives (cong₂ _,_ negatives zeros)
  where
  module S = Signed S
  module T = Signed T
  positives : n₊ S.d ≡ n₊ T.d
  positives = ℕₚ.≤-antisym (positive-bound S T.L T.d T.factors) (positive-bound T S.L S.d S.factors)
  negatives : n₋ S.d ≡ n₋ T.d
  negatives = ℕₚ.≤-antisym (negative-bound S T.L T.d T.factors) (negative-bound T S.L S.d S.factors)
  zeros : n₀ S.d ≡ n₀ T.d
  zeros = ℕₚ.+-cancelˡ-≡ (n₊ S.d ℕ.+ n₋ S.d) _ _
    (trans (counts S.d) (sym (trans (cong₂ (λ p q → p ℕ.+ q ℕ.+ n₀ T.d) positives negatives) (counts T.d))))

inertia : (G : Mat n) → Symmetric G → Inertia
inertia G s = count (Signed.d (signed G s))

inertia-unique : {G : Mat n} (s : Symmetric G) (S : Signed G) → count (Signed.d S) ≡ inertia G s
inertia-unique {G = G} s S = sylvester S (signed G s)

-- Invariance under invertible congruence.
pull-symmetric : {G : Mat n} → Symmetric G → (E : Fin m → Fin n → Carrier) → Symmetric (pull E G)
pull-symmetric {G = G} s E i k = bil-sym G s (E i) (E k)

inertia-congruent : {G : Mat n} (s : Symmetric G) (E F : Mat n) → E · F ≋ I → F · E ≋ I →
  inertia (pull E G) (pull-symmetric s E) ≡ inertia G s
inertia-congruent s E F EF FE = inertia-unique s (congruence E F EF FE (signed (pull E _) (pull-symmetric s E)))
