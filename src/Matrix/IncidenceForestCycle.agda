{-# OPTIONS --safe --without-K #-}
-- A nonempty Core of a finite multigraph contains a cycle: the converse direction of leaf elimination.
--
-- `Matrix.IncidenceForest.peel` stops either at the empty graph or at a `Core`: a nonempty set of alive edges
-- in which every non-loop edge has another alive edge at each end.  `core⇒loop⊎cycle` shows that such a
-- core contains an alive loop or a `Cycle`: a closed non-backtracking walk of alive edges, that is a cyclic sequence of
-- darts (oriented edges) in which each dart starts where the previous one ends and no dart is the same edge as its predecessor.
-- (A shortest such closed walk is a simple cycle; parallel edges give cycles of length 2.)
--
-- Proof: without loops every alive dart has an alive successor (decidable search), so iterating a successor
-- function gives an infinite non-backtracking walk.  Darts are encoded injectively into Fin (n * 2);
-- the pigeonhole principle (`Data.Fin.Properties.pigeonhole`) gives two equal darts on the walk, and the segment between them
-- is the closed walk.  No classical principle is used: every choice is a bounded search over Fin n.
-- Together with `peel`: a finite multigraph is peelable to the empty graph or contains a loop or a cycle.
-- Reference: Diestel, Graph Theory, Section 1.5 (a graph with minimum degree at least 2 contains a cycle).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Matrix.IncidenceForestCycle {m n : ℕ} (src dst : Fin n → Fin m) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (+-suc; +-identityʳ; n<1+n)
open import Data.Fin.Base using (toℕ; combine) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?; _≟_; pigeonhole; combine-injective)
open import Data.Vec.Base using (lookup)
open import Data.Bool.Base using (true)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂; ∃₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable.Core using (_×?_; _⊎?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Matrix.IncidenceForest src dst

------------------------------------------------------------------------
-- Darts and non-backtracking walks

Dart : Set
Dart = Fin n × Fin 2

edge : Dart → Fin n
edge = proj₁

tail head : Dart → Fin m
tail (e , fz) = src e
tail (e , fs _) = dst e
head (e , fz) = dst e
head (e , fs _) = src e

-- d′ continues d along an alive edge, without immediate backtracking.
Follows : Alive → Dart → Dart → Set
Follows a d d′ = (lookup a (edge d′) ≡ true) × (head d ≡ tail d′) × (edge d′ ≢ edge d)

data Trail (a : Alive) : Dart → Dart → Set where
  nil : ∀ {d} → Trail a d d
  cons : ∀ {d d′ d″} → Follows a d d′ → Trail a d′ d″ → Trail a d d″

Loop : Alive → Set
Loop a = ∃ λ e → (lookup a e ≡ true) × (src e ≡ dst e)

-- A closed non-backtracking walk: a trail from d to d′ whose last dart is followed by d.
Cycle : Alive → Set
Cycle a = ∃₂ λ d d′ → Trail a d d′ × Follows a d′ d

------------------------------------------------------------------------
-- Successor darts

private
  head-touches : ∀ d → touches (head d) (edge d)
  head-touches (e , fz) = inj₂ refl
  head-touches (e , fs _) = inj₁ refl

  successor : ∀ a → (∀ e → lookup a e ≡ true → src e ≢ dst e) → Core a →
    ∀ d → lookup a (edge d) ≡ true → ∃ λ d′ → Follows a d d′
  successor a noloop (_ , nl) d al = go (any? (λ e′ → (lookup a e′ ≟ᵇ true) ×? (¬? (e′ ≟ edge d)) ×?
      (head d ≟ src e′ ⊎? head d ≟ dst e′)))
    where
    go : Dec (∃ λ e′ → (lookup a e′ ≡ true) × (e′ ≢ edge d) × touches (head d) e′) → ∃ λ d′ → Follows a d d′
    go (yes (e′ , al′ , ne , inj₁ h)) = (e′ , fz) , al′ , h , ne
    go (yes (e′ , al′ , ne , inj₂ h)) = (e′ , fs fz) , al′ , h , ne
    go (no none) = ⊥-elim′ (nl (edge d) (head d)
      (al , noloop _ al , head-touches d , λ e′ al′ ne t → none (e′ , al′ , ne , t)))
      where open import Data.Empty renaming (⊥-elim to ⊥-elim′)

  Live : Alive → Set
  Live a = Σ Dart λ d → lookup a (edge d) ≡ true

  next : ∀ a → (∀ e → lookup a e ≡ true → src e ≢ dst e) → Core a → Live a → Live a
  next a noloop c (d , al) = let d′ , f = successor a noloop c d al in d′ , proj₁ f

  walk : ∀ a (noloop : ∀ e → lookup a e ≡ true → src e ≢ dst e) (c : Core a) → Live a → ℕ → Live a
  walk a noloop c x₀ zero = x₀
  walk a noloop c x₀ (suc k) = next a noloop c (walk a noloop c x₀ k)

  walk-follows : ∀ a noloop c x₀ k →
    Follows a (proj₁ (walk a noloop c x₀ k)) (proj₁ (walk a noloop c x₀ (suc k)))
  walk-follows a noloop c x₀ k with walk a noloop c x₀ k
  ... | d , al = proj₂ (successor a noloop c d al)

  snoc : ∀ {a d d′ d″} → Trail a d d′ → Follows a d′ d″ → Trail a d d″
  snoc nil f = cons f nil
  snoc (cons f t) g = cons f (snoc t g)

  trail : ∀ a noloop c x₀ k i →
    Trail a (proj₁ (walk a noloop c x₀ i)) (proj₁ (walk a noloop c x₀ (k + i)))
  trail a noloop c x₀ zero i = nil
  trail a noloop c x₀ (suc k) i = snoc (trail a noloop c x₀ k i) (walk-follows a noloop c x₀ (k + i))

  encode : Dart → Fin (n * 2)
  encode (e , s) = combine e s

  encode-injective : ∀ {d d′} → encode d ≡ encode d′ → d ≡ d′
  encode-injective {e , s} {e′ , s′} h with combine-injective e s e′ s′ h
  ... | refl , refl = refl

  gap : ∀ {i j} → i < j → ∃ λ k → j ≡ suc (k + i)
  gap (s≤s z≤n) = _ , cong suc (sym (+-identityʳ _))
  gap {suc i} {suc j} (s≤s p@(s≤s _)) with gap p
  ... | k , refl = k , cong suc (sym (+-suc k i))

------------------------------------------------------------------------
-- Main results

core⇒cycle : ∀ a → Core a → (∀ e → lookup a e ≡ true → src e ≢ dst e) → Cycle a
core⇒cycle a c@((e , al) , _) noloop with pigeonhole (n<1+n (n * 2)) f
  where
  x₀ : Live a
  x₀ = (e , fz) , al
  f : Fin (suc (n * 2)) → Fin (n * 2)
  f i = encode (proj₁ (walk a noloop c x₀ (toℕ i)))
... | i , j , i<j , eq with gap i<j
...   | k , jk = d , d′ , trail a noloop c x₀ k (toℕ i) , subst (Follows a d′) q (walk-follows a noloop c x₀ (k + toℕ i))
  where
  x₀ : Live a
  x₀ = (e , fz) , al
  d d′ : Dart
  d = proj₁ (walk a noloop c x₀ (toℕ i))
  d′ = proj₁ (walk a noloop c x₀ (k + toℕ i))
  q : proj₁ (walk a noloop c x₀ (suc (k + toℕ i))) ≡ d
  q = trans (cong (λ t → proj₁ (walk a noloop c x₀ t)) (sym jk)) (sym (encode-injective eq))

core⇒loop⊎cycle : ∀ a → Core a → Loop a ⊎ Cycle a
core⇒loop⊎cycle a c with any? (λ e → (lookup a e ≟ᵇ true) ×? (src e ≟ dst e))
... | yes l = inj₁ l
... | no nl = inj₂ (core⇒cycle a c (λ e al h → nl (e , al , h)))
