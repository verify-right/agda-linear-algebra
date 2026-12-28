{-# OPTIONS --safe --without-K #-}
-- Summation by parts for majorization: decreasing weights respect prefix domination.
--
-- For lists s, xs of equal length put W s xs = Σᵢ sᵢ·xsᵢ. With Eₖ = T (drop k b) − T (drop k a) the
-- tail-sum differences, summation by parts gives
--     W s b − W s a = s₁·E₀ + Σ_{k≥1} (s_{k+1} − s_k)·Eₖ.
-- If s is decreasing and every Eₖ ≤ 0 (equivalently, by `Arithmetic.Majorization.excess-tail`, every
-- prefix sum of a is at most that of b at equal total), each term is ≥ 0, so (`abel-head`)
--     hd s · (T b − T a) ≤ W s b − W s a,     hd [] = 0,
-- and at equal totals (`weights-mono`) W s a ≤ W s b.
-- Instance (`squares-mono`): taking sᵢ = aᵢ + bᵢ, decreasing for decreasing a, b, gives
--     Σ aᵢ² ≤ Σ bᵢ²   whenever a is majorized by b,
-- the finite Karamata inequality for x ↦ x² (Karamata 1932; Hardy–Littlewood–Pólya, Inequalities, Thm. 108).
-- Convex piecewise-linear functionals are handled by `Arithmetic.Legendre.≼⇒excess` instead: they are
-- nonnegative combinations of the hinges x ↦ max(x − t, 0), whose sums are the excess functions.
module Arithmetic.AbelMajorization where

open import Data.List.Base using (List; []; _∷_; length; drop; zipWith; map)
open import Data.Nat.Properties using (suc-injective)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_≤_ to _≤ₙ_)
open import Data.Integer.Base using (ℤ; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
import Data.Integer.Base
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P; T; excess-tail)
open import Arithmetic.SortedConcat using (Decreasing)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)

W : List ℤ → List ℤ → ℤ
W [] _ = 0ℤ
W _ [] = 0ℤ
W (s ∷ ss) (x ∷ xs) = s * x + W ss xs

hd : List ℤ → ℤ
hd [] = 0ℤ
hd (x ∷ _) = x

-- Tail-sum domination: every suffix of b sums to at most the matching suffix of a.
Tails : List ℤ → List ℤ → Set
Tails a b = ∀ k → T (drop k b) ≤ᶻ T (drop k a)

tails-tail : ∀ {x y a b} → Tails (x ∷ a) (y ∷ b) → Tails a b
tails-tail h k = h (suc k)

abel-head : ∀ s a b → length a ≡ length b → length s ≡ length a → Decreasing s → Tails a b →
            hd s * (T b - T a) ≤ᶻ W s b - W s a
abel-head [] [] [] _ _ _ _ = ZP.≤-reflexive (PE.trans (ZP.*-zeroˡ 0ℤ) PE.refl)
abel-head (s₀ ∷ []) (a₀ ∷ []) (b₀ ∷ []) _ _ _ _ =
  ZP.≤-reflexive (eq s₀ a₀ b₀)
  where eq : ∀ u x y → u * (y + 0ℤ - (x + 0ℤ)) ≡ u * y + 0ℤ - (u * x + 0ℤ)
        eq = solve-∀
abel-head (s₀ ∷ s₁ ∷ ss) (a₀ ∷ a₁ ∷ as) (b₀ ∷ b₁ ∷ bs) lab ls (s₁≤s₀ ∷ ds) tl
  with abel-head (s₁ ∷ ss) (a₁ ∷ as) (b₁ ∷ bs) (suc-injective lab) (suc-injective ls) ds (tails-tail tl)
... | ih = ZP.≤-trans (ZP.≤-reflexive (shift s₀ a₀ b₀ (T (b₁ ∷ bs)) (T (a₁ ∷ as))))
             (ZP.≤-trans (ZP.+-monoʳ-≤ (s₀ * (b₀ - a₀)) step)
                         (ZP.≤-reflexive (join s₀ a₀ b₀ (W (s₁ ∷ ss) (b₁ ∷ bs)) (W (s₁ ∷ ss) (a₁ ∷ as)))))
  where
  E₁≤0 : T (b₁ ∷ bs) - T (a₁ ∷ as) ≤ᶻ 0ℤ
  E₁≤0 = ZP.i≤j⇒i-j≤0 (tl 1)
  step : s₀ * (T (b₁ ∷ bs) - T (a₁ ∷ as)) ≤ᶻ W (s₁ ∷ ss) (b₁ ∷ bs) - W (s₁ ∷ ss) (a₁ ∷ as)
  step = ZP.≤-trans (ZP.*-monoʳ-≤-nonPos _ s₁≤s₀) ih
    where instance _ = Data.Integer.Base.nonPositive E₁≤0
  shift : ∀ u x y p q → u * (y + p - (x + q)) ≡ u * (y - x) + u * (p - q)
  shift = solve-∀
  join : ∀ u x y p q → u * (y - x) + (p - q) ≡ u * y + p - (u * x + q)
  join = solve-∀

weights-mono : ∀ s a b → length a ≡ length b → length s ≡ length a → Decreasing s →
               T a ≡ T b → Tails a b → W s a ≤ᶻ W s b
weights-mono s a b lab ls ds tot tl =
  ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ _)))
    (ZP.≤-trans (ZP.+-monoʳ-≤ (W s a) (ZP.≤-trans (ZP.≤-reflexive (PE.sym zeroed)) (abel-head s a b lab ls ds tl)))
                (ZP.≤-reflexive (r (W s a) (W s b))))
  where
  zeroed : hd s * (T b - T a) ≡ 0ℤ
  zeroed = PE.trans (PE.cong (λ u → hd s * (T b - u)) tot) (PE.trans (PE.cong (hd s *_) (ZP.+-inverseʳ (T b))) (ZP.*-zeroʳ (hd s)))
  r : ∀ x y → x + (y - x) ≡ y
  r = solve-∀

------------------------------------------------------------------------
-- The quadratic instance: Σ aᵢ² ≤ Σ bᵢ² for a majorized by b.

-- Σ xᵢ² is the diagonal weighting.
sq : List ℤ → ℤ
sq xs = W xs xs

sum2 : List ℤ → List ℤ → List ℤ
sum2 = zipWith _+_

length-sum2 : ∀ a b → length a ≡ length b → length (sum2 a b) ≡ length a
length-sum2 [] [] _ = PE.refl
length-sum2 (x ∷ a) (y ∷ b) l = PE.cong suc (length-sum2 a b (suc-injective l))

sum2-decreasing : ∀ a b → length a ≡ length b → Decreasing a → Decreasing b → Decreasing (sum2 a b)
sum2-decreasing [] [] _ _ _ = []
sum2-decreasing (x ∷ []) (y ∷ []) _ _ _ = [-]
sum2-decreasing (x ∷ x′ ∷ a) (y ∷ y′ ∷ b) l (x′≤x ∷ da) (y′≤y ∷ db) =
  ZP.+-mono-≤ x′≤x y′≤y ∷ sum2-decreasing (x′ ∷ a) (y′ ∷ b) (suc-injective l) da db

-- (a + b)·b − (a + b)·a = b·b − a·a, entrywise and summed.
abel-squares : ∀ a b → length a ≡ length b → W (sum2 a b) b - W (sum2 a b) a ≡ sq b - sq a
abel-squares [] [] _ = PE.refl
abel-squares (x ∷ a) (y ∷ b) l =
  PE.trans (PE.cong (λ u → (x + y) * y + W (sum2 a b) b - ((x + y) * x + u)) PE.refl)
  (PE.trans (regroup ((x + y) * y) (W (sum2 a b) b) ((x + y) * x) (W (sum2 a b) a))
  (PE.trans (PE.cong₂ _+_ (diff x y) (abel-squares a b (suc-injective l)))
            (PE.sym (regroup (y * y) (W b b) (x * x) (W a a)))))
  where
  regroup : ∀ p q r t → p + q - (r + t) ≡ (p - r) + (q - t)
  regroup = solve-∀
  diff : ∀ u v → (u + v) * v - (u + v) * u ≡ v * v - u * u
  diff = solve-∀

squares-mono : ∀ a b → length a ≡ length b → Decreasing a → Decreasing b →
               T a ≡ T b → Tails a b → sq a ≤ᶻ sq b
squares-mono a b l da db tot tl = ZP.0≤i-j⇒j≤i nonneg
  where
  nonneg : 0ℤ ≤ᶻ sq b - sq a
  nonneg = ZP.≤-trans
    (ZP.i≤j⇒0≤j-i (weights-mono (sum2 a b) a b l (length-sum2 a b l) (sum2-decreasing a b l da db) tot tl))
    (ZP.≤-reflexive (abel-squares a b l))
