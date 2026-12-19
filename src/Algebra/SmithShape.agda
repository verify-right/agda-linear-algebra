{-# OPTIONS --safe --without-K #-}
-- The shape of a Smith normal form over a commutative ring, independent of how pivots are found.
--
-- `_∥_` is divisibility. `Smith A` says that A is diagonal with a nonzero pivot dividing every later entry
-- (`off-diagonal`, `chain`). `Reduced B` is the result of one pivot step: B is equivalent to a matrix
-- `corner g rest` whose pivot g divides every entry of `rest`. `front` moves a chosen entry to the top left, and
-- `∥-sandwich` shows that if d divides every entry of A then d divides every entry of U·A·V.
-- Pivot search is not part of this module: `Algebra.EuclideanSmith` finds pivots by Euclid's algorithm and
-- `Algebra.ChainSmith` by choosing an entry that divides all others.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SmithShape {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.Block R using (rows; cols; scale-rows)
open import Matrix.Equivalence R
open import Matrix.Corner R
open import Matrix.RingOperations R using (swap-pair)

------------------------------------------------------------------------
-- Divisibility.

infix 4 _∥_
_∥_ : Carrier → Carrier → Set _
a ∥ b = ∃ λ x → b ≈ a * x

∥-refl : ∀ {a} → a ∥ a
∥-refl = 1# , sym (*-identityʳ _)

∥-trans : ∀ {a b d} → d ∥ a → a ∥ b → d ∥ b
∥-trans {a} {b} {d} (x , e) (y , f) = x * y , trans f (trans (*-congʳ e) (*-assoc d x y))

∥-cong : ∀ {a b b′} → b ≈ b′ → a ∥ b → a ∥ b′
∥-cong e (x , f) = x , trans (sym e) f

∥-zero : ∀ {a} → a ∥ 0#
∥-zero {a} = 0# , sym (zeroʳ a)


------------------------------------------------------------------------
-- Divisibility of the entries of U·A·V.

∥-sum : ∀ {k} d (f : Fin k → Carrier) → (∀ l → d ∥ f l) → d ∥ sum f
∥-sum {ℕ.zero} d f h = ∥-zero
∥-sum {ℕ.suc k} d f h with h Fin.zero | ∥-sum d (λ l → f (Fin.suc l)) (λ l → h (Fin.suc l))
... | x , e | y , g = x + y , trans (+-cong e g) (sym (distribˡ d x y))

∥-mulʳ : ∀ {d a} b → d ∥ a → d ∥ a * b
∥-mulʳ {d} {a} b (x , e) = x * b , trans (*-congʳ e) (*-assoc d x b)

∥-mulˡ : ∀ {d b} a → d ∥ b → d ∥ a * b
∥-mulˡ {d} {b} a h = ∥-cong (*-comm b a) (∥-mulʳ a h)

∥-sandwich : ∀ {m k l n} d (U : Matrix m k) (A : Matrix k l) (V : Matrix l n) →
  (∀ i j → d ∥ A i j) → ∀ i j → d ∥ (U · A · V) i j
∥-sandwich d U A V h i j = ∥-sum d _ (λ p → ∥-mulʳ (V p j) (∥-sum d _ (λ q → ∥-mulˡ (U i q) (h q p))))

------------------------------------------------------------------------
-- The Smith form: diagonal, each entry dividing all later entries.

data Smith : ∀ {m n} → Matrix m n → Set (c ⊔ ℓ) where
  no-rows : ∀ {n} (A : Matrix 0 n) → Smith A
  no-cols : ∀ {m} (A : Matrix m 0) → Smith A
  zeros : ∀ {m n} (A : Matrix m n) → A ≋ O → Smith A
  pivot : ∀ {m n} {A : Matrix (ℕ.suc m) (ℕ.suc n)} (d : Carrier) (D : Matrix m n) →
    ¬ (d ≈ 0#) → A ≋ corner d D → (∀ i j → d ∥ D i j) → Smith D → Smith A

record Result {m n} (A : Matrix m n) : Set (c ⊔ ℓ) where
  field
    D : Matrix m n
    equivalent : Equivalent A D
    normal : Smith D
open Result public

------------------------------------------------------------------------
-- The pivot loop, on a matrix with nonzero top-left entry.

record Reduced {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) : Set (c ⊔ ℓ) where
  field
    C : Matrix (ℕ.suc m) (ℕ.suc n)
    to-C : Equivalent B C
    g : Carrier
    g≢0 : ¬ (g ≈ 0#)
    rest : Matrix m n
    shape : C ≋ corner g rest
    divides-rest : ∀ i j → g ∥ rest i j
open Reduced public

reduced-trans : ∀ {m n} {B B′ : Matrix (ℕ.suc m) (ℕ.suc n)} → Equivalent B B′ → Reduced B′ → Reduced B
reduced-trans e r = record
  { C = C r ; to-C = eq-trans e (to-C r) ; g = g r ; g≢0 = g≢0 r ; rest = rest r
  ; shape = shape r ; divides-rest = divides-rest r }


-- x + (−q)·p = 0 when p divides x with quotient q.
vanish : ∀ x p → (d : p ∥ x) → x + (- proj₁ d) * p ≈ 0#
vanish x p (q , e) = trans (+-cong e (sym (RP.-‿distribˡ-* q p)))
  (trans (+-congʳ (*-comm p q)) (-‿inverseʳ (q * p)))
  where import Algebra.Properties.Ring ring as RP

-- Change the divisor along an equality.
∥-mono : ∀ {a a′ b} → a ≈ a′ → a ∥ b → a′ ∥ b
∥-mono e (x , f) = x , trans f (*-congʳ e)

add-entries : ∀ x y → 1# * x + 1# * y ≈ x + y
add-entries x y = +-cong (*-identityˡ x) (*-identityˡ y)

------------------------------------------------------------------------
-- Moving a nonzero entry to the top left.

record Front {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) (i : Fin (ℕ.suc m)) (j : Fin (ℕ.suc n)) : Set (c ⊔ ℓ) where
  field
    moved : Matrix (ℕ.suc m) (ℕ.suc n)
    to-moved : Equivalent B moved
    corner-entry : moved Fin.zero Fin.zero ≈ B i j
open Front public

-- Swap column j to the front, then row i.
front : ∀ {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) i j → Front B i j
front {m} {n} B i j = record
  { moved = rowswap i B₁
  ; to-moved = row-equiv i (col-equiv j)
  ; corner-entry = trans (row-entry i B₁) (col-entry j i)
  }
  where
  colswap : Fin (ℕ.suc n) → Matrix (ℕ.suc m) (ℕ.suc n) → Matrix (ℕ.suc m) (ℕ.suc n)
  colswap Fin.zero X = X
  colswap (Fin.suc j) X = cols (Pair.forward swap-pair) Fin.zero (Fin.suc j) X
  rowswap : Fin (ℕ.suc m) → Matrix (ℕ.suc m) (ℕ.suc n) → Matrix (ℕ.suc m) (ℕ.suc n)
  rowswap Fin.zero X = X
  rowswap (Fin.suc i) X = rows (Pair.forward swap-pair) Fin.zero (Fin.suc i) X
  B₁ = colswap j B
  -- The swap block [[0,1],[1,0]] picks the second entry.
  pick-second : ∀ x y → 0# * x + 1# * y ≈ y
  pick-second x y = trans (+-congʳ (zeroˡ x)) (trans (+-identityˡ _) (*-identityˡ y))
  col-equiv : ∀ j → Equivalent B (colswap j B)
  col-equiv Fin.zero = refl-equivalent
  col-equiv (Fin.suc j) = eq-col-step (block-col swap-pair {Fin.zero} {Fin.suc j} (λ ())) refl-equivalent
  col-entry : ∀ j i → colswap j B i Fin.zero ≈ B i j
  col-entry Fin.zero i = refl
  col-entry (Fin.suc j) i = pick-second (B i Fin.zero) (B i (Fin.suc j))
  row-equiv : ∀ i → Equivalent B B₁ → Equivalent B (rowswap i B₁)
  row-equiv Fin.zero e = e
  row-equiv (Fin.suc i) e = eq-row-step (block-row swap-pair {Fin.zero} {Fin.suc i} (λ ())) e
  row-entry : ∀ i (X : Matrix (ℕ.suc m) (ℕ.suc n)) → rowswap i X Fin.zero Fin.zero ≈ X i Fin.zero
  row-entry Fin.zero X = refl
  row-entry (Fin.suc i) X = pick-second (X Fin.zero Fin.zero) (X (Fin.suc i) Fin.zero)

------------------------------------------------------------------------
-- Consequences of the Smith form.

open import Data.Fin.Base using (toℕ)

-- Entries off the diagonal vanish.
off-diagonal : ∀ {m n} {A : Matrix m n} → Smith A → ∀ i j → ¬ (toℕ i P.≡ toℕ j) → A i j ≈ 0#
off-diagonal (no-rows A) () j ne
off-diagonal (no-cols A) i () ne
off-diagonal (zeros A z) i j ne = z i j
off-diagonal (pivot d D nz e div s) Fin.zero Fin.zero ne = ⊥-elim (ne P.refl)
off-diagonal (pivot d D nz e div s) Fin.zero (Fin.suc j) ne = e Fin.zero (Fin.suc j)
off-diagonal (pivot d D nz e div s) (Fin.suc i) Fin.zero ne = e (Fin.suc i) Fin.zero
off-diagonal (pivot d D nz e div s) (Fin.suc i) (Fin.suc j) ne =
  trans (e (Fin.suc i) (Fin.suc j)) (off-diagonal s i j (λ eq → ne (P.cong ℕ.suc eq)))

-- Each diagonal entry divides the next: the invariant-factor chain.
chain : ∀ {m n} {A : Matrix (ℕ.suc m) (ℕ.suc n)} → Smith A →
  ∀ (i : Fin m) (j : Fin n) → A Fin.zero Fin.zero ∥ A (Fin.suc i) (Fin.suc j)
chain (zeros A z) i j = ∥-cong (sym (z (Fin.suc i) (Fin.suc j))) ∥-zero
chain (pivot d D nz e div s) i j = ∥-cong (sym (e (Fin.suc i) (Fin.suc j)))
  (∥-mono′ (sym (e Fin.zero Fin.zero)) (div i j))
  where
  ∥-mono′ : ∀ {a a′ b} → a ≈ a′ → a ∥ b → a′ ∥ b
  ∥-mono′ eq (x , f) = x , trans f (*-congʳ eq)
