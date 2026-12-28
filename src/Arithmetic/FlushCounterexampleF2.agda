{-# OPTIONS --safe --without-K #-}
-- The flushing lemma needs a field-size hypothesis: an explicit obstruction over 𝔽₂.
--
-- Flushing lemma (Chen–Yuan, arXiv:2611.28474v2, Lemma 3.4, as reported). Let M₁,…,M_c be a×b matrices over a field F,
-- rᵢ = rank [M₁ … Mᵢ] − rank [M₁ … Mᵢ₋₁] and R = Σ rᵢ. If |F| > R, some invertible U has
--   colspan [(M₁U)|_{[r₁]} … (M_cU)|_{[r_c]}] = colspan [M₁ … M_c],
-- where (-)|_{[r]} keeps the first r columns.
--
-- Counterexample over 𝔽₂ (a = 3, b = 2, c = 3), written with rows w₁ = (1,0), w₂ = (0,1), w₃ = (1,1):
--   Mᵢ has the single nonzero row w at position i, so Mᵢ = eᵢ wᵢ.
-- Then [M₁ M₂ M₃] has rank 3, each Mᵢ adds rank rᵢ = 1, and R = 3 > |𝔽₂| = 2 fails the hypothesis |F| > R.
-- With u₁ the first column of U, the first column of MᵢU is (wᵢ·u₁) eᵢ. The three wᵢ are all nonzero vectors of 𝔽₂²,
-- so for every u₁ some wᵢ·u₁ = 0, and the flushed 3×3 matrix is diagonal with a zero entry. It is not surjective,
-- for any U, invertible or not. The proof enumerates all 16 matrices U.
--
-- This shows that the size hypothesis is necessary for the lemma. It does not decide Theorem 3.2 over small fields.
module Arithmetic.FlushCounterexampleF2 where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; _∨_; not)
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Vectors over 𝔽₂ = Bool (addition xor, multiplication ∧).
V2 V3 : Set
V2 = Bool × Bool
V3 = Bool × Bool × Bool

dot : V2 → V2 → Bool
dot (a , b) (c , d) = (a ∧ c) xor (b ∧ d)

-- A 3×2 matrix is given by its three rows.
M32 : Set
M32 = V2 × V2 × V2

mulV : M32 → V2 → V3
mulV (r₁ , r₂ , r₃) u = dot r₁ u , dot r₂ u , dot r₃ u

zero2 : V2
zero2 = false , false

M₁ M₂ M₃ : M32
M₁ = (true , false) , zero2 , zero2
M₂ = zero2 , (false , true) , zero2
M₃ = zero2 , zero2 , (true , true)

-- A 2×2 matrix U is given by its columns.
U2 : Set
U2 = V2 × V2

-- The flushed columns: the first column of Mᵢ U, i = 1,2,3 (each rᵢ = 1).
flushed : U2 → V3 × V3 × V3
flushed (u₁ , _) = mulV M₁ u₁ , mulV M₂ u₁ , mulV M₃ u₁

-- Column span over 𝔽₂: the set of combinations x₁c₁ + x₂c₂ + x₃c₃.
smul : Bool → V3 → V3
smul s (a , b , c) = s ∧ a , s ∧ b , s ∧ c

add3 : V3 → V3 → V3
add3 (a , b , c) (a′ , b′ , c′) = a xor a′ , b xor b′ , c xor c′

comb : V3 × V3 × V3 → V3 → V3
comb (c₁ , c₂ , c₃) (x₁ , x₂ , x₃) = add3 (smul x₁ c₁) (add3 (smul x₂ c₂) (smul x₃ c₃))

_≟₃_ : V3 → V3 → Bool
(a , b , c) ≟₃ (a′ , b′ , c′) = eq a a′ ∧ eq b b′ ∧ eq c c′
  where eq : Bool → Bool → Bool
        eq x y = not (x xor y)

-- `inSpan cols y` decides y ∈ colspan cols by testing the eight coefficient vectors.
inSpan : V3 × V3 × V3 → V3 → Bool
inSpan cols y =
  t false false false ∨ t false false true ∨ t false true false ∨ t false true true ∨
  t true false false ∨ t true false true ∨ t true true false ∨ t true true true
  where t = λ a b c → comb cols (a , b , c) ≟₃ y

-- [M₁ M₂ M₃] has the columns e₁ (M₁, column 1), e₂ (M₂, column 2) and e₃ (M₃, column 1), so its span is 𝔽₂³.
unflushed : V3 × V3 × V3
unflushed = (true , false , false) , (false , true , false) , (false , false , true)

full-span : ∀ a b c → inSpan unflushed (a , b , c) ≡ true
full-span false false false = refl
full-span false false true = refl
full-span false true false = refl
full-span false true true = refl
full-span true false false = refl
full-span true false true = refl
full-span true true false = refl
full-span true true true = refl

-- Unreached target for each U: eᵢ with wᵢ·u₁ = 0.
missing : U2 → V3
missing (u₁ , _) with dot (true , false) u₁
... | false = true , false , false
... | true with dot (false , true) u₁
...   | false = false , true , false
...   | true = false , false , true

-- No U flushes: the flushed columns never span 𝔽₂³.
no-flush : ∀ U → inSpan (flushed U) (missing U) ≡ false
no-flush ((false , false) , _) = refl
no-flush ((false , true) , _) = refl
no-flush ((true , false) , _) = refl
no-flush ((true , true) , _) = refl
