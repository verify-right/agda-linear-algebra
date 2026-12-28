{-# OPTIONS --safe --without-K #-}
-- Sorted concatenation of decreasing signed types.
--
-- For decreasing integer lists a, b, the sorted concatenation `a ⊕ b` is the decreasing list obtained by
-- sorting a ++ b (insertion sort, standard-library `Data.List.Sort.InsertionSort` for the reversed order).
-- Results: `⊕-decreasing`, `⊕-total` (T (a ⊕ b) = T a + T b), `⊕-length`, and `⊕-↭` (a ⊕ b ↭ b ⊕ a; two
-- decreasing lists that are permutations of each other are equal as value sequences).
-- Reference: Cornut–Peche Irissarry §1.5 (sorted concatenation of types).
module Arithmetic.SortedConcat where

open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Integer.Base using (ℤ; _+_)
open import Data.Integer.Properties using (≤-decTotalOrder)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-sym)
import Data.List.Relation.Binary.Permutation.Propositional.Properties as ↭P
open import Relation.Binary.Bundles using (DecTotalOrder)
import Relation.Binary.Construct.Flip.EqAndOrd as Flip
import Data.List.Relation.Unary.Sorted.TotalOrder as Sorted
import Data.List.Sort.Base as SB
import Data.List.Sort.InsertionSort as IS
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Arithmetic.Majorization using (T; T-++; length-++)

≥-order : DecTotalOrder _ _ _
≥-order = Flip.decTotalOrder ≤-decTotalOrder

module S = SB.SortingAlgorithm (IS.insertionSort ≥-order)

Decreasing : List ℤ → Set _
Decreasing = Sorted.Sorted (DecTotalOrder.totalOrder ≥-order)

infixr 5 _⊕_
_⊕_ : List ℤ → List ℤ → List ℤ
a ⊕ b = S.sort (a ++ b)

⊕-decreasing : ∀ a b → Decreasing (a ⊕ b)
⊕-decreasing a b = S.sort-↗ (a ++ b)

-- the total is invariant under permutation
T-↭ : ∀ {xs ys} → xs ↭ ys → T xs ≡ T ys
T-↭ refl = PE.refl
T-↭ (prep x p) = PE.cong (λ t → x + t) (T-↭ p)
T-↭ (swap x y p) = PE.trans (PE.cong (λ t → x + (y + t)) (T-↭ p)) (sw x y _)
  where sw : ∀ a b c → a + (b + c) ≡ b + (a + c)
        sw = solve-∀
T-↭ (trans p q) = PE.trans (T-↭ p) (T-↭ q)

⊕-total : ∀ a b → T (a ⊕ b) ≡ T a + T b
⊕-total a b = PE.trans (T-↭ (S.sort-↭ (a ++ b))) (T-++ a b)

⊕-length : ∀ a b → length (a ⊕ b) ≡ length a ℕ.+ length b
⊕-length a b = PE.trans (↭P.↭-length (S.sort-↭ (a ++ b))) (length-++ a b)

-- commutative up to permutation; both sides are decreasing, so they agree as lists of values
⊕-↭ : ∀ a b → (a ⊕ b) ↭ (b ⊕ a)
⊕-↭ a b = trans (S.sort-↭ (a ++ b)) (trans (↭P.++-comm a b) (↭-sym (S.sort-↭ (b ++ a))))

-- Example (computed): (3, 1) ⊕ (2, 0) = (3, 2, 1, 0).
private
  open import Data.Integer.Base using (+_; 0ℤ)
  ex : (+ 3 ∷ + 1 ∷ []) ⊕ (+ 2 ∷ 0ℤ ∷ []) ≡ + 3 ∷ + 2 ∷ + 1 ∷ 0ℤ ∷ []
  ex = PE.refl
