{-# OPTIONS --safe --without-K #-}
-- Leaf elimination for multigraphs: a forest is a graph that peels away edge by edge.
--
-- A set of alive edges is a bit vector.  An edge e with endpoint v is a leaf edge when no other alive edge
-- touches v and e is not a loop.  `PeelTo a b` records a sequence of leaf-edge removals from a to b.
-- `peel` decides, for every a, either that peeling reaches the empty graph (a is a forest) or that it
-- stops at a nonempty graph without leaf edges (`Core`: every alive edge is a loop or has another alive edge
-- at both ends).  A finite graph with such a core contains a cycle; that walk argument is not formalised here,
-- so `Core` is a certificate of "not peelable", not an explicit cycle.
-- A peeling to the empty graph yields a proper 2-colouring (`forest-colouring`), which
-- `Matrix.IncidenceUnoriented` turns into total unimodularity of the unoriented incidence matrix.
-- Reference: Diestel, Graph Theory, Section 1.5 (every forest has a vertex of degree at most 1).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Matrix.IncidenceForest {m n : ℕ} (src dst : Fin n → Fin m) where

open import Data.Nat.Base using (zero; suc; _+_; _<_)
open import Data.Nat.Properties using (n<1+n; +-monoʳ-<)
open import Data.Nat.Induction using (<-rec)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (any?; all?; _≟_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; _[_]≔_; replicate)
open import Data.Vec.Properties using (lookup∘update; lookup∘update′; lookup-replicate)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Bool.Properties using (not-involutive) renaming (_≟_ to _≟ᵇ_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable.Core using (_×?_; _⊎?_; ¬?)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)

Alive : Set
Alive = Vec Bool n

touches : Fin m → Fin n → Set
touches v e = (v ≡ src e) ⊎ (v ≡ dst e)

-- e is a non-loop edge with endpoint v, and no other alive edge touches v.
Leaf : Alive → Fin n → Fin m → Set
Leaf a e v = (lookup a e ≡ true) × (src e ≢ dst e) × touches v e ×
  (∀ e′ → lookup a e′ ≡ true → e′ ≢ e → ¬ touches v e′)

-- A nonempty alive set with no leaf edge.
Core : Alive → Set
Core a = (∃ λ e → lookup a e ≡ true) × (∀ e v → ¬ Leaf a e v)

Empty : Alive → Set
Empty a = ∀ e → lookup a e ≡ false

data PeelTo : Alive → Alive → Set where
  stop : ∀ {a} → PeelTo a a
  step : ∀ {a b} e v → Leaf a e v → PeelTo (a [ e ]≔ false) b → PeelTo a b

------------------------------------------------------------------------
-- Decision

private
  bit : Bool → ℕ
  bit true = 1
  bit false = 0

  count : ∀ {k} → Vec Bool k → ℕ
  count [] = 0
  count (x ∷ xs) = bit x + count xs

  count-kill : ∀ {k} (e : Fin k) (a : Vec Bool k) → lookup a e ≡ true → count (a [ e ]≔ false) < count a
  count-kill zero (true ∷ as) refl = n<1+n (count as)
  count-kill (suc e) (x ∷ as) h = +-monoʳ-< (bit x) (count-kill e as h)

  leaf? : ∀ a e v → Dec (Leaf a e v)
  leaf? a e v = (lookup a e ≟ᵇ true) ×? (¬? (src e ≟ dst e) ×?
    ((v ≟ src e ⊎? v ≟ dst e) ×?
    all? (λ e′ → (lookup a e′ ≟ᵇ true) →-dec (¬? (e′ ≟ e) →-dec ¬? ((v ≟ src e′) ⊎? (v ≟ dst e′))))))
    where
    open import Relation.Nullary.Decidable.Core using (_→-dec_)

  not-true : ∀ b → b ≢ true → b ≡ false
  not-true true ne = ⊥-elim (ne refl)
  not-true false ne = refl

peel : ∀ a → Σ Alive λ b → PeelTo a b × (Empty b ⊎ Core b)
peel a = <-rec (λ N → ∀ a → count a ≡ N → Σ Alive λ b → PeelTo a b × (Empty b ⊎ Core b))
  go (count a) a refl
  where
  go : ∀ N → (∀ {M} → M < N → ∀ a → count a ≡ M → Σ Alive λ b → PeelTo a b × (Empty b ⊎ Core b)) →
    ∀ a → count a ≡ N → Σ Alive λ b → PeelTo a b × (Empty b ⊎ Core b)
  go N rec a refl = decide (any? (λ e → any? (λ v → leaf? a e v)))
    where
    decide : Dec (∃ λ e → ∃ λ v → Leaf a e v) → Σ Alive λ b → PeelTo a b × (Empty b ⊎ Core b)
    decide (yes (e , v , l)) with rec (count-kill e a (proj₁ l)) (a [ e ]≔ false) refl
    ... | b , p , r = b , step e v l p , r
    decide (no none) = a , stop , stuck (any? (λ e → lookup a e ≟ᵇ true))
      where
      stuck : Dec (∃ λ e → lookup a e ≡ true) → Empty a ⊎ Core a
      stuck (yes ne) = inj₂ (ne , λ e v l → none (e , v , l))
      stuck (no none′) = inj₁ (λ e → not-true (lookup a e) λ h → none′ (e , h))

------------------------------------------------------------------------
-- Colouring

-- A vertex colouring that separates the endpoints of every alive edge.
Valid : Alive → (Fin m → Bool) → Set
Valid a side = ∀ e → lookup a e ≡ true → side (src e) ≡ not (side (dst e))

private
  pick : ∀ {p} {P : Set p} → Dec P → Bool → Bool → Bool
  pick (yes _) c s = c
  pick (no _) c s = s

  pick-yes : ∀ {p} {P : Set p} (d : Dec P) c s → P → pick d c s ≡ c
  pick-yes (yes _) c s _ = refl
  pick-yes (no ¬p) c s p = contradiction p ¬p

  pick-no : ∀ {p} {P : Set p} (d : Dec P) c s → ¬ P → pick d c s ≡ s
  pick-no (yes p) c s ¬p = contradiction p ¬p
  pick-no (no _) c s _ = refl

  -- recolour vertex v with c
  recolour : (Fin m → Bool) → Fin m → Bool → Fin m → Bool
  recolour side v c x = pick (x ≟ v) c (side x)

  at : ∀ side v c x → x ≡ v → recolour side v c x ≡ c
  at side v c x e = pick-yes (x ≟ v) c (side x) e

  off : ∀ side v c x → x ≢ v → recolour side v c x ≡ side x
  off side v c x ne = pick-no (x ≟ v) c (side x) ne

  alive-after : ∀ (a : Alive) (e e′ : Fin n) → e′ ≢ e → lookup (a [ e ]≔ false) e′ ≡ lookup a e′
  alive-after a e e′ ne = lookup∘update′ {i = e′} {j = e} ne a false

  -- Recolour the leaf v of e to differ from the other end of e.
  colour-step : ∀ {a e v} → Leaf a e v → ∀ side → Valid (a [ e ]≔ false) side → ∃ λ side′ → Valid a side′
  colour-step {a} {e} {v} (_ , proper , end , free) side ok = side′ , valid
    where
    colourOf : touches v e → Bool
    colourOf (inj₁ _) = not (side (dst e))
    colourOf (inj₂ _) = not (side (src e))

    side′ = recolour side v (colourOf end)

    same-src : ∀ e′ → lookup a e′ ≡ true → e′ ≢ e → side′ (src e′) ≡ side (src e′)
    same-src e′ h ne = off side v _ (src e′) (λ p → free e′ h ne (inj₁ (sym p)))

    same-dst : ∀ e′ → lookup a e′ ≡ true → e′ ≢ e → side′ (dst e′) ≡ side (dst e′)
    same-dst e′ h ne = off side v _ (dst e′) (λ p → free e′ h ne (inj₂ (sym p)))

    at-e : (t : touches v e) → recolour side v (colourOf t) (src e) ≡ not (recolour side v (colourOf t) (dst e))
    at-e (inj₁ p) = trans (at side v _ (src e) (sym p))
      (cong not (sym (off side v _ (dst e) (λ q → proper (trans (sym p) (sym q))))))
    at-e (inj₂ p) = trans (off side v _ (src e) (λ q → proper (trans q p)))
      (trans (sym (not-involutive (side (src e)))) (cong not (sym (at side v _ (dst e) (sym p)))))

    valid : Valid a side′
    valid e′ h with e′ ≟ e
    ... | yes refl = at-e end
    ... | no ne = trans (same-src e′ h ne) (trans (ok e′ (trans (alive-after a e e′ ne) h))
      (cong not (sym (same-dst e′ h ne))))

colour-lift : ∀ {a b} → PeelTo a b → (∃ λ side → Valid b side) → ∃ λ side → Valid a side
colour-lift stop c = c
colour-lift {a} (step e v l p) c = colour-step {a} {e} {v} l (proj₁ (colour-lift p c)) (proj₂ (colour-lift p c))

-- A peeling to the empty graph yields a proper 2-colouring of the alive edges.
forest-colouring : ∀ {a b} → PeelTo a b → Empty b → ∃ λ side → Valid a side
forest-colouring {b = b} p z = colour-lift p ((λ _ → true) , λ e h → contradiction (trans (sym h) (z e)) λ ())
