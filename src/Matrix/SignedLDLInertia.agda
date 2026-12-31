{-# OPTIONS --safe --without-K #-}
-- Sylvester's law of inertia for rational symmetric matrices.
--   n₊ d, n₋ d, n₀ d : the numbers of positive, negative and zero weights
--   counts           : n₊ d + n₋ d + n₀ d = n
--   positive-bound   : for G = L·diag(d)·Lᵀ with L invertible and any
--   negative-bound     G = L′·diag(d′)·L′ᵀ (L′ of any shape), n₊ d ≤ n₊ d′, n₋ d ≤ n₋ d′
--   sylvester        : two decompositions with L invertible have equal counts
--   inertia          : the counts of `Matrix.SignedLDL.signed`
-- Proof of the bound: if n₊ d′ < n₊ d, the fewer than n linear conditions
--   (xᵀL)ⱼ = 0 for dⱼ ≤ 0,   (xᵀL′)ⱼ = 0 for d′ⱼ > 0
-- have a solution x ≠ 0, and then xᵀGx is both positive and nonpositive.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, Theorem 4.5.8.
module Matrix.SignedLDLInertia where

open import Data.Rational.Base
open import Data.Rational.Properties
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕₚ
open import Data.Nat.Solver using () renaming (module +-*-Solver to ℕSolver)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (any?)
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
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (sum; sum-cong-≋; sum-zero; I; delta-left; *-distribˡ-sum)
import Matrix.Dependence
open import Algebra.RationalOrder using (square-nonneg)
open import Matrix.SymmetricForm using (*-nonneg)
open import Matrix.DiagonalForm
open import Matrix.LDLDecision using (Mat)
open import Matrix.SignedLDL
open ≡-Reasoning
open +-*-Solver
open ℕSolver using () renaming (solve to ℕ-solve; _:+_ to _ℕ:+_; _:=_ to _ℕ:=_)

private
  variable n m : ℕ

  inverse : ∀ a → ¬ a ≡ 0ℚ → ∃ λ b → a * b ≡ 1ℚ
  inverse a a≢0 = 1/ a , *-inverseʳ a
    where instance _ = ≢-nonZero a≢0

  module Dep = Matrix.Dependence +-*-commutativeRing (_≟ 0ℚ) inverse (λ ())

n₊ n₋ n₀ : (Fin n → ℚ) → ℕ
n₊ d = length (filter (λ j → 0ℚ <? d j) (allFin _))
n₋ d = length (filter (λ j → d j <? 0ℚ) (allFin _))
n₀ d = length (filter (λ j → d j ≟ 0ℚ) (allFin _))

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

  one-sign : ∀ q → indicator (0ℚ <? q) ℕ.+ indicator (q <? 0ℚ) ℕ.+ indicator (q ≟ 0ℚ) ≡ 1
  one-sign q with 0ℚ <? q | q <? 0ℚ | q ≟ 0ℚ
  ... | yes p | yes r | _     = ⊥-elim (<-asym p r)
  ... | yes p | no _  | yes e = ⊥-elim (<-irrefl (sym e) p)
  ... | no _  | yes r | yes e = ⊥-elim (<-irrefl e r)
  ... | yes _ | no _  | no _  = refl
  ... | no _  | yes _ | no _  = refl
  ... | no _  | no _  | yes _ = refl
  ... | no p  | no r  | no e with <-cmp q 0ℚ
  ...   | tri< lt _ _ = ⊥-elim (r lt)
  ...   | tri≈ _ eq _ = ⊥-elim (e eq)
  ...   | tri> _ _ gt = ⊥-elim (p gt)

  trichotomy : (d : Fin n → ℚ) → ∀ js →
    length (filter (λ j → 0ℚ <? d j) js) ℕ.+ length (filter (λ j → d j <? 0ℚ) js)
      ℕ.+ length (filter (λ j → d j ≟ 0ℚ) js) ≡ length js
  trichotomy d [] = refl
  trichotomy d (j ∷ js) = trans
    (cong₂ ℕ._+_ (cong₂ ℕ._+_ (length-filter-∷ (λ j → 0ℚ <? d j) j js) (length-filter-∷ (λ j → d j <? 0ℚ) j js))
      (length-filter-∷ (λ j → d j ≟ 0ℚ) j js))
    (trans (ℕ-solve 6 (λ a x b y c z → a ℕ:+ x ℕ:+ (b ℕ:+ y) ℕ:+ (c ℕ:+ z) ℕ:= a ℕ:+ b ℕ:+ c ℕ:+ (x ℕ:+ y ℕ:+ z)) refl
              (indicator (0ℚ <? d j)) _ (indicator (d j <? 0ℚ)) _ (indicator (d j ≟ 0ℚ)) _)
      (cong₂ ℕ._+_ (one-sign (d j)) (trichotomy d js)))

counts : (d : Fin n → ℚ) → n₊ d ℕ.+ n₋ d ℕ.+ n₀ d ≡ n
counts {n} d = trans (trichotomy d (allFin n)) (length-tabulate (λ j → j))

private
  sum-nonneg : ∀ k (f : Fin k → ℚ) → (∀ i → 0ℚ ≤ f i) → 0ℚ ≤ sum f
  sum-nonneg zero f h = ≤-refl
  sum-nonneg (suc k) f h = +-mono-≤ (h fzero) (sum-nonneg k (λ i → f (fsuc i)) (λ i → h (fsuc i)))

  sum-positive : ∀ k (f : Fin k → ℚ) → (∀ i → 0ℚ ≤ f i) → ∀ i → 0ℚ < f i → 0ℚ < sum f
  sum-positive (suc k) f h fzero p = +-mono-<-≤ p (sum-nonneg k (λ i → f (fsuc i)) (λ i → h (fsuc i)))
  sum-positive (suc k) f h (fsuc i) p =
    +-mono-≤-< (h fzero) (sum-positive k (λ i → f (fsuc i)) (λ i → h (fsuc i)) i p)

  square-positive : ∀ c → c ≢ 0ℚ → 0ℚ < c * c
  square-positive c c≢0 with <-cmp 0ℚ (c * c)
  ... | tri< p _ _ = p
  ... | tri> _ _ p = ⊥-elim (<-irrefl refl (<-≤-trans p (square-nonneg c)))
  ... | tri≈ _ e _ = ⊥-elim (c≢0 (begin
    c                     ≡⟨ sym (*-identityˡ c) ⟩
    1ℚ * c                ≡⟨ cong (_* c) (sym (*-inverseˡ c)) ⟩
    (1/ c * c) * c        ≡⟨ *-assoc (1/ c) c c ⟩
    1/ c * (c * c)        ≡⟨ cong (1/ c *_) (sym e) ⟩
    1/ c * 0ℚ             ≡⟨ *-zeroʳ (1/ c) ⟩
    0ℚ                    ∎))
    where instance _ = ≢-nonZero c≢0

  -- The term of weight w at coordinate c.
  term-rearrange : ∀ c w → c * c * w ≡ c * (w * c)
  term-rearrange c w = trans (*-assoc c c w) (cong (c *_) (*-comm c w))

  term-zero : ∀ c w → c ≡ 0ℚ → c * (w * c) ≡ 0ℚ
  term-zero c w e = trans (cong (_* (w * c)) e) (*-zeroˡ (w * c))

  term-nonneg : ∀ c w → (¬ 0ℚ < w → c ≡ 0ℚ) → 0ℚ ≤ c * (w * c)
  term-nonneg c w vanish with 0ℚ <? w
  ... | yes p = subst (0ℚ ≤_) (term-rearrange c w) (*-nonneg (square-nonneg c) (<⇒≤ p))
  ... | no ¬p = ≤-reflexive (sym (term-zero c w (vanish ¬p)))

  term-nonpos : ∀ c w → (0ℚ < w → c ≡ 0ℚ) → c * (w * c) ≤ 0ℚ
  term-nonpos c w vanish with 0ℚ <? w
  ... | yes p = ≤-reflexive (term-zero c w (vanish p))
  ... | no ¬p = subst (_≤ 0ℚ) (term-rearrange c w)
    (subst (c * c * w ≤_) (*-zeroʳ (c * c)) (*-monoˡ-≤-nonNeg (c * c) {{nonNegative (square-nonneg c)}} (≮⇒≥ ¬p)))

module _ {G : Mat n} (S : Signed G) where
  open Signed S

  positive-bound : (L′ : Fin n → Fin m → ℚ) (d′ : Fin m → ℚ) → Factors G L′ d′ → n₊ d ℕ.≤ n₊ d′
  positive-bound {m} L′ d′ f′ with n₊ d ℕₚ.≤? n₊ d′
  ... | yes le = le
  ... | no gt = ⊥-elim contradiction
    where
    positive? = λ j → 0ℚ <? d j
    positive′? = λ j → 0ℚ <? d′ j
    column : Fin n → Fin n → ℚ
    column j i = L i j
    column′ : Fin m → Fin n → ℚ
    column′ j i = L′ i j
    others = filter (λ j → ¬? (positive? j)) (allFin n)
    positives′ = filter positive′? (allFin m)
    conditions : List (Fin n → ℚ)
    conditions = map column others ++ map column′ positives′

    few : length conditions ℕ.< n
    few = subst (ℕ._< n) (sym (trans (length-++ (map column others))
            (cong₂ ℕ._+_ (length-map column others) (length-map column′ positives′))))
          (ℕₚ.<-≤-trans (ℕₚ.+-monoʳ-< (length others) (ℕₚ.≰⇒> gt)) (ℕₚ.≤-reflexive total))
      where
      total : length others ℕ.+ n₊ d ≡ n
      total = trans (ℕₚ.+-comm (length others) (n₊ d))
        (trans (split positive? (allFin n)) (length-tabulate (λ j → j)))

    contradiction : ⊥
    contradiction with Dep.dependent (λ i k → lookup conditions k i) few
    ... | x , (i₀ , x≢0) , dep = <-irrefl refl (<-≤-trans form>0 form≤0)
      where
      orthogonal : ∀ {c} → c ∈ conditions → dot x c ≡ 0ℚ
      orthogonal c∈ = trans (cong (dot x) (lookup-index c∈)) (dep (index c∈))
      vanish : ∀ j → ¬ 0ℚ < d j → coord L x j ≡ 0ℚ
      vanish j ¬p = orthogonal (∈-++⁺ˡ (∈-map⁺ column (∈-filter⁺ (λ j → ¬? (positive? j)) (∈-allFin j) ¬p)))
      vanish′ : ∀ j → 0ℚ < d′ j → coord L′ x j ≡ 0ℚ
      vanish′ j p = orthogonal (∈-++⁺ʳ (map column others) (∈-map⁺ column′ (∈-filter⁺ positive′? (∈-allFin j) p)))

      -- x = (xᵀL)·M, so some coordinate of x in the basis L is nonzero.
      nonzero : ∃ λ j → coord L x j ≢ 0ℚ
      nonzero with any? (λ j → ¬? (coord L x j ≟ 0ℚ))
      ... | yes w = w
      ... | no none = ⊥-elim (x≢0 (begin
        x i₀                                   ≡⟨ sym (delta-left i₀ x) ⟩
        sum (λ j → I i₀ j * x j)               ≡⟨ sum-cong-≋ {n} (λ j → trans (cong (_* x j) (I-sym i₀ j)) (*-comm (I j i₀) (x j))) ⟩
        dot x (λ j → I j i₀)                   ≡⟨ dot-congʳ x (λ j → sym (right-inverse j i₀)) ⟩
        dot x (λ j → dot (L j) (λ k → M k i₀)) ≡⟨ sym (dot-assoc x L (λ k → M k i₀)) ⟩
        dot (coord L x) (λ k → M k i₀)         ≡⟨ sum-cong-≋ {n} (λ k → trans (cong (_* M k i₀) (zero-at k)) (*-zeroˡ (M k i₀))) ⟩
        sum {n} (λ _ → 0ℚ)                     ≡⟨ sum-zero n ⟩
        0ℚ                                     ∎))
        where
        zero-at : ∀ k → coord L x k ≡ 0ℚ
        zero-at k with coord L x k ≟ 0ℚ
        ... | yes e = e
        ... | no ne = ⊥-elim (none (k , ne))

      form>0 : 0ℚ < form G x
      form>0 with nonzero
      ... | j , ne with 0ℚ <? d j
      ...   | no ¬p = ⊥-elim (ne (vanish j ¬p))
      ...   | yes p = subst (0ℚ <_) (sym (diagonal-bil {L = L} {d} factors x x))
        (sum-positive n _ (λ j → term-nonneg (coord L x j) (d j) (vanish j)) j
          (subst (0ℚ <_) (term-rearrange (coord L x j) (d j))
            (subst (_< coord L x j * coord L x j * d j) (*-zeroʳ (coord L x j * coord L x j))
              (*-monoʳ-<-pos (coord L x j * coord L x j) {{positive (square-positive (coord L x j) ne)}} p))))

      form≤0 : form G x ≤ 0ℚ
      form≤0 = subst (_≤ 0ℚ) (sym (diagonal-bil {L = L′} {d′} f′ x x))
        (sum-nonpos m _ (λ j → term-nonpos (coord L′ x j) (d′ j) (vanish′ j)))

------------------------------------------------------------------------
-- Negative weights: apply the bound to −G.

private
  negate-factors : {G : Mat n} {L : Fin n → Fin m → ℚ} {d : Fin m → ℚ} → Factors G L d →
    Factors (λ i k → - G i k) L (λ j → - d j)
  negate-factors {m = m} {G} {L} {d} f i k = trans (cong -_ (f i k)) (sym (begin
    sum (λ j → L i j * - d j * L k j)      ≡⟨ sum-cong-≋ {m} (λ j → solve 3 (λ p q r → p :* :- q :* r := con (- 1ℚ) :* (p :* q :* r)) refl (L i j) (d j) (L k j)) ⟩
    sum (λ j → - 1ℚ * (L i j * d j * L k j)) ≡⟨ sym (*-distribˡ-sum {m} (- 1ℚ) (λ j → L i j * d j * L k j)) ⟩
    - 1ℚ * sum (λ j → L i j * d j * L k j)   ≡⟨ solve 1 (λ x → con (- 1ℚ) :* x := :- x) refl _ ⟩
    - sum (λ j → L i j * d j * L k j)         ∎))

  negated : {G : Mat n} → Signed G → Signed (λ i k → - G i k)
  negated S = record
    { L = L ; M = M ; d = λ j → - d j ; factors = negate-factors {L = L} {d} factors
    ; right-inverse = right-inverse ; left-inverse = left-inverse }
    where open Signed S

  n₋-negated : (d : Fin n → ℚ) → n₋ d ≡ n₊ (λ j → - d j)
  n₋-negated d = cong length (filter-≐ (λ j → d j <? 0ℚ) (λ j → 0ℚ <? - d j)
    ((λ p → neg-antimono-< p) , (λ {j} p → subst (_< 0ℚ) (solve 1 (λ x → :- (:- x) := x) refl (d j)) (neg-antimono-< p))) (allFin _))

negative-bound : {G : Mat n} (S : Signed G) (L′ : Fin n → Fin m → ℚ) (d′ : Fin m → ℚ) → Factors G L′ d′ →
  n₋ (Signed.d S) ℕ.≤ n₋ d′
negative-bound S L′ d′ f′ = subst₂ ℕ._≤_ (sym (n₋-negated (Signed.d S))) (sym (n₋-negated d′))
  (positive-bound (negated S) L′ (λ j → - d′ j) (negate-factors {L = L′} {d′} f′))

------------------------------------------------------------------------
-- Sylvester's law of inertia.

Inertia : Set
Inertia = ℕ × ℕ × ℕ

count : (Fin n → ℚ) → Inertia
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
