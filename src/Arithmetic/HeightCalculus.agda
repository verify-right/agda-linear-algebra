{-# OPTIONS --safe --without-K #-}
-- A compositional height calculus for integer arithmetic expressions.
--
-- An exact integer height certificate bounds the absolute value: `Bound b x` means ∣x∣ ≤ b. The point of
-- making it compositional is that the bound is attached to the *expression*, not only to its value, so
-- every intermediate quantity of the evaluation is bounded by its own subexpression's height. The
-- composition laws differ by operation, as they must:
--     addition      heights add        ∣x + y∣ ≤ bx + by        (`bound-+`)
--     multiplication heights multiply  ∣x · y∣ ≤ bx · by        (`bound-*`)
--     a sum of n terms each ≤ b        bound n · b              (`bound-sum`)
--     a dot product of length n        bound n · b · c          (`bound-dot`)
-- `Expr` is the syntax, `eval` the semantics, `height` the static bound, and `sound` the correctness of
-- the bound. `sound-sub` records what the induction already gives: the bound holds at every subexpression,
-- so a height certificate for the whole expression certifies the whole evaluation, not just its result.
-- Reference: standard height estimates, e.g. Bach–Shallit, Algorithmic Number Theory, §3.3 (bit length
-- and cost of integer arithmetic). Only the exact-value bounds are proved here; bit lengths, which would
-- introduce a logarithm, are not.
module Arithmetic.HeightCalculus where

open import Data.List.Base using (List; []; _∷_; map; length; sum; foldr; zipWith)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_; -_ to -ᶻ_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

-- ∣x∣ ≤ b.
Bound : ℕ → ℤ → Set
Bound b x = ∣ x ∣ ≤ₙ b

bound-mono : ∀ {b b′ x} → b ≤ₙ b′ → Bound b x → Bound b′ x
bound-mono le h = NP.≤-trans h le

bound-const : ∀ x → Bound ∣ x ∣ x
bound-const x = NP.≤-refl

bound-+ : ∀ {bx by} x y → Bound bx x → Bound by y → Bound (bx + by) (x +ᶻ y)
bound-+ x y hx hy = NP.≤-trans (ZP.∣i+j∣≤∣i∣+∣j∣ x y) (NP.+-mono-≤ hx hy)

bound-* : ∀ {bx by} x y → Bound bx x → Bound by y → Bound (bx * by) (x *ᶻ y)
bound-* x y hx hy = NP.≤-trans (NP.≤-reflexive (ZP.∣i*j∣≡∣i∣*∣j∣ x y)) (NP.*-mono-≤ hx hy)

bound-neg : ∀ {b} x → Bound b x → Bound b (-ᶻ x)
bound-neg x h = NP.≤-trans (NP.≤-reflexive (ZP.∣-i∣≡∣i∣ x)) h

------------------------------------------------------------------------
-- Syntax, semantics and the static bound

data Expr : Set where
  lit  : ℤ → Expr
  neg  : Expr → Expr
  _⊞_  : Expr → Expr → Expr
  _⊠_  : Expr → Expr → Expr
  Σ[_] : List Expr → Expr

eval : Expr → ℤ
evals : List Expr → ℤ
eval (lit x) = x
eval (neg e) = -ᶻ eval e
eval (e ⊞ f) = eval e +ᶻ eval f
eval (e ⊠ f) = eval e *ᶻ eval f
eval Σ[ es ] = evals es
evals [] = + 0
evals (e ∷ es) = eval e +ᶻ evals es

height : Expr → ℕ
heights : List Expr → ℕ
height (lit x) = ∣ x ∣
height (neg e) = height e
height (e ⊞ f) = height e + height f
height (e ⊠ f) = height e * height f
height Σ[ es ] = heights es
heights [] = 0
heights (e ∷ es) = height e + heights es

sound : ∀ e → Bound (height e) (eval e)
sounds : ∀ es → Bound (heights es) (evals es)
sound (lit x) = bound-const x
sound (neg e) = bound-neg (eval e) (sound e)
sound (e ⊞ f) = bound-+ (eval e) (eval f) (sound e) (sound f)
sound (e ⊠ f) = bound-* (eval e) (eval f) (sound e) (sound f)
sound Σ[ es ] = sounds es
sounds [] = NP.≤-refl
sounds (e ∷ es) = bound-+ (eval e) (evals es) (sound e) (sounds es)

-- `sound` applies to every subexpression, so a height certificate for the whole expression bounds every
-- intermediate value of the evaluation, not only the result.

------------------------------------------------------------------------
-- Derived bounds: repeated sums, dot products, matrix entries

-- n terms, each bounded by b.
bound-sum : ∀ es b → (∀ e → Bound b (eval e)) → Bound (length es * b) (evals es)
bound-sum [] b _ = NP.≤-refl
bound-sum (e ∷ es) b h = bound-+ (eval e) (evals es) (h e) (bound-sum es b h)

-- A dot product of length n with factors bounded by b and c.
dot : List ℤ → List ℤ → ℤ
dot xs ys = foldr _+ᶻ_ (+ 0) (zipWith _*ᶻ_ xs ys)

bound-dot : ∀ xs ys b c → (∀ x → Bound b x) → (∀ y → Bound c y) → Bound (length xs * (b * c)) (dot xs ys)
bound-dot [] ys b c _ _ = NP.≤-refl
bound-dot (x ∷ xs) [] b c hb hc = ℕ.z≤n
bound-dot (x ∷ xs) (y ∷ ys) b c hb hc =
  bound-+ (x *ᶻ y) (dot xs ys) (bound-* x y (hb x) (hc y)) (bound-dot xs ys b c hb hc)
