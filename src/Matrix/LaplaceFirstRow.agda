{-# OPTIONS --safe --without-K #-}
-- Laplace expansion of the determinant along the first row.
--
--   det A = Σ_a (-1)^a · A₀ₐ · det (A with row 0 and column a removed)
--
-- `det` of `Matrix.Determinant` sums ε(σ)·∏ᵢ A_{iσᵢ} over words σ. Splitting
-- off the first letter a (`weighted-first`) leaves the words σ with
-- ε(a ∷ σ) ≠ 0, which are the words without the letter a (`ε-has`). They
-- are the images τ ↦ map (punchIn a) τ of the words over Fin n
-- (`box-punch`). The function τ ↦ ε(a ∷ map (punchIn a) τ) is alternating
-- (`alt-map`), so by `square-alternating` it equals ε(τ) times its value on
-- the identity word, which is (-1)^a (`ε-punch`). No determinant of a
-- permutation is needed.
--
-- Source: Mathlib `Matrix.det_succ_row_zero`
-- (https://github.com/leanprover-community/mathlib4/blob/35ec9f9683d3b0b7779e3c3cad1eee404e19498b/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean);
-- constructive counterpart with the Leibniz formula over words as in
-- `Matrix.Determinant`. S. Lang, Algebra, Chapter XIII, Proposition 4.16 /
-- Corollary 4.17 (expansion along a row).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.LaplaceFirstRow {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; punchIn; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; allFin)
open import Data.Vec.Properties using (tabulate-∘; tabulate-allFin)
open import Data.Product.Base using (proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Data.Fin.Properties using (<-cmp)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Alternating R using (Alternating; alt-map)
open import Matrix.Determinant R
open import Matrix.Determinant.Sign R
  using (ε; ε-alternating; square-alternating; ε-identity; sgn; sgn-self; sgn-<; sgn->; Pr)
open import Matrix.Base semiring using (Matrix)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)

private
  variable n : ℕ

-- (-1)^k
ep : ℕ → Carrier
ep zero = 1#
ep (suc k) = - ep k

------------------------------------------------------------------------
-- Removing a summand

sum-punch : (a : Fin (suc n)) (g : Fin (suc n) → Carrier) →
            sum g ≈ g a + sum (λ b → g (punchIn a b))
sum-punch Fin.zero g = refl
sum-punch {suc n} (Fin.suc a) g =
  trans (+-congˡ (sum-punch a (λ b → g (Fin.suc b))))
        (solve 3 (λ x y z → x :+ (y :+ z) := y :+ (x :+ z)) refl _ _ _)

------------------------------------------------------------------------
-- Words containing a letter

data Has {m : ℕ} (a : Fin m) : ∀ {d} → Vec (Fin m) d → Set where
  here  : ∀ {d} {v : Vec (Fin m) d} → Has a (a ∷ v)
  there : ∀ {d} {b} {v : Vec (Fin m) d} → Has a v → Has a (b ∷ v)

Pr-has : ∀ {m d} {a : Fin m} {v : Vec (Fin m) d} → Has a v → Pr a v ≈ 0#
Pr-has {a = a} here = trans (*-congʳ (sgn-self a)) (zeroˡ _)
Pr-has (there {b = b} h) = trans (*-congˡ (Pr-has h)) (zeroʳ _)

ε-has : ∀ {m d} {a : Fin m} {v : Vec (Fin m) d} → Has a v → ε (a ∷ v) ≈ 0#
ε-has h = trans (*-congʳ (Pr-has h)) (zeroˡ _)

-- A sum over words that vanishes on the words containing a letter a is the
-- sum over the words of the other letters.
box-punch : ∀ {d} (a : Fin (suc n)) (F : Vec (Fin (suc n)) d → Carrier) →
  (∀ v → Has a v → F v ≈ 0#) → box F ≈ box (λ τ → F (map (punchIn a) τ))
box-punch {d = zero} a F z = refl
box-punch {n} {d = suc d} a F z = begin
  sum (λ b → box (λ v → F (b ∷ v)))
    ≈⟨ sum-punch a (λ b → box (λ v → F (b ∷ v))) ⟩
  box (λ v → F (a ∷ v)) + sum (λ b → box (λ v → F (punchIn a b ∷ v)))
    ≈⟨ +-cong head tail ⟩
  0# + sum (λ b → box (λ τ → F (punchIn a b ∷ map (punchIn a) τ)))
    ≈⟨ +-identityˡ _ ⟩
  sum (λ b → box (λ τ → F (punchIn a b ∷ map (punchIn a) τ))) ∎
  where
  head : box (λ v → F (a ∷ v)) ≈ 0#
  head = trans (box-cong {d = d} {F = λ v → F (a ∷ v)} {G = λ _ → 0#} (λ v → z _ here)) (box-const-zero {m = suc n} {d = d})
  tail : sum (λ b → box (λ v → F (punchIn a b ∷ v))) ≈ sum (λ b → box (λ τ → F (punchIn a b ∷ map (punchIn a) τ)))
  tail = sum-cong-≋ (λ b → box-punch {d = d} a (λ v → F (punchIn a b ∷ v)) (λ v h → z _ (there h)))

------------------------------------------------------------------------
-- The sign of a letter inserted before the other letters

sgn-suc : ∀ {m} (a b : Fin m) → sgn (Fin.suc a) (Fin.suc b) ≈ sgn a b
sgn-suc a b = go (<-cmp a b)
  where
  go : Tri (a Fin.< b) (a P.≡ b) (b Fin.< a) → sgn (Fin.suc a) (Fin.suc b) ≈ sgn a b
  go (tri< a<b _ _) = trans (sgn-< (ℕ.s≤s a<b)) (sym (sgn-< a<b))
  go (tri≈ _ P.refl _) = trans (sgn-self (Fin.suc a)) (sym (sgn-self a))
  go (tri> _ _ b<a) = trans (sgn-> (ℕ.s≤s b<a)) (sym (sgn-> b<a))

Pr-map-suc : ∀ {m d} (a : Fin m) (v : Vec (Fin m) d) → Pr (Fin.suc a) (map Fin.suc v) ≈ Pr a v
Pr-map-suc a [] = refl
Pr-map-suc a (b ∷ v) = *-cong (sgn-suc a b) (Pr-map-suc a v)

Pr-zero-suc : ∀ {m d} (v : Vec (Fin m) d) → Pr (Fin.zero {m}) (map Fin.suc v) ≈ 1#
Pr-zero-suc [] = refl
Pr-zero-suc (b ∷ v) = trans (*-cong (sgn-< {a = Fin.zero} {b = Fin.suc b} (ℕ.s≤s ℕ.z≤n)) (Pr-zero-suc v)) (*-identityˡ 1#)

ε-map-suc : ∀ {m d} (v : Vec (Fin m) d) → ε (map Fin.suc v) ≈ ε v
ε-map-suc [] = refl
ε-map-suc (a ∷ v) = *-cong (Pr-map-suc a v) (ε-map-suc v)

ε-zero-suc : ∀ {m d} (v : Vec (Fin m) d) → ε (Fin.zero {m} ∷ map Fin.suc v) ≈ ε v
ε-zero-suc v = trans (*-cong (Pr-zero-suc v) (ε-map-suc v)) (*-identityˡ _)

-- The word of the letters other than a, in increasing order.
others : (a : Fin (suc n)) → Vec (Fin (suc n)) n
others a = tabulate (punchIn a)

ε-cong≡ : ∀ {m d} {v w : Vec (Fin m) d} → v P.≡ w → ε v ≈ ε w
ε-cong≡ e = reflexive (P.cong ε e)

ε-punch : (a : Fin (suc n)) → ε (a ∷ others a) ≈ ep (toℕ a)
ε-punch {n} Fin.zero = begin
  ε (Fin.zero ∷ tabulate (punchIn (Fin.zero {n})))
    ≈⟨ ε-cong≡ (P.cong (Fin.zero ∷_) (tabulate-allFin (punchIn (Fin.zero {n})))) ⟩
  ε (Fin.zero ∷ map Fin.suc (allFin n))
    ≈⟨ ε-zero-suc (allFin n) ⟩
  ε (allFin n)
    ≈⟨ ε-identity n ⟩
  1# ∎
ε-punch {suc n} (Fin.suc a) = begin
  ε (Fin.suc a ∷ Fin.zero ∷ tabulate (λ i → Fin.suc (punchIn a i)))
    ≈⟨ ε-cong≡ (P.cong (λ w → Fin.suc a ∷ Fin.zero ∷ w) (tabulate-∘ Fin.suc (punchIn a))) ⟩
  ε (Fin.suc a ∷ Fin.zero ∷ map Fin.suc (others a))
    ≈⟨ proj₁ (proj₁ (ε-alternating (suc (suc n)))) (Fin.suc a) Fin.zero (map Fin.suc (others a)) ⟩
  - ε (Fin.zero ∷ Fin.suc a ∷ map Fin.suc (others a))
    ≈⟨ -‿cong (ε-zero-suc (a ∷ others a)) ⟩
  - ε (a ∷ others a)
    ≈⟨ -‿cong (ε-punch a) ⟩
  - ep (toℕ a) ∎

-- ε(a ∷ map (punchIn a) τ) = (-1)^a ε(τ) for words of length n over Fin n.
ε-insert : (a : Fin (suc n)) (τ : Vec (Fin n) n) → ε (a ∷ map (punchIn a) τ) ≈ ε τ * ep (toℕ a)
ε-insert {n} a τ = begin
  G τ ≈⟨ square-alternating {G = G} (alt-map (punchIn a) (proj₂ (ε-alternating (suc n)) a)) τ ⟩
  ε τ * G (allFin n)
    ≈⟨ *-congˡ (trans (ε-cong≡ (P.cong (a ∷_) (P.sym (tabulate-allFin (punchIn a))))) (ε-punch a)) ⟩
  ε τ * ep (toℕ a) ∎
  where
  G : Vec (Fin n) n → Carrier
  G v = ε (a ∷ map (punchIn a) v)

------------------------------------------------------------------------
-- The expansion

term-map : ∀ {m k d} (rs : Vec (Fin m → Carrier) d) (f : Fin k → Fin m) (τ : Vec (Fin k) d) →
           term rs (map f τ) P.≡ term (map (λ r j → r (f j)) rs) τ
term-map [] f [] = P.refl
term-map (r ∷ rs) f (x ∷ τ) = P.cong (r (f x) *_) (term-map rs f τ)

-- Cofactor of the entry (0, a): the sign (-1)^a and the determinant of A
-- without row 0 and column a.
minor : ∀ {n} (a : Fin (suc n)) → Matrix (suc n) (suc n) → Matrix n n
minor a A i j = A (Fin.suc i) (punchIn a j)

cofactor-term : ∀ {n} (a : Fin (suc n)) (A : Matrix (suc n) (suc n)) →
  weighted (λ σ → ε (a ∷ σ)) (tabulate (λ i → A (Fin.suc i))) ≈ ep (toℕ a) * det (minor a A)
cofactor-term {n} a A = begin
  box (λ σ → ε (a ∷ σ) * term rs σ)
    ≈⟨ box-punch a (λ σ → ε (a ∷ σ) * term rs σ) (λ σ h → trans (*-congʳ (ε-has h)) (zeroˡ _)) ⟩
  box (λ τ → ε (a ∷ map f τ) * term rs (map f τ))
    ≈⟨ box-cong {d = n} (λ τ → trans (*-cong (ε-insert a τ) (reflexive (term-map rs f τ)))
         (solve 3 (λ e s t → (e :* s) :* t := s :* (e :* t)) refl (ε τ) (ep (toℕ a)) (term (map (λ r j → r (f j)) rs) τ))) ⟩
  box (λ τ → ep (toℕ a) * (ε τ * term rs' τ))
    ≈⟨ box-scale {d = n} (ep (toℕ a)) _ ⟩
  ep (toℕ a) * box (λ τ → ε τ * term rs' τ)
    ≈⟨ *-congˡ (reflexive (P.cong (λ w → box (λ τ → ε τ * term w τ)) (P.sym (tabulate-∘ (λ r j → r (f j)) (λ i → A (Fin.suc i)))))) ⟩
  ep (toℕ a) * det (minor a A) ∎
  where
  f = punchIn a
  rs = tabulate (λ i → A (Fin.suc i))
  rs' = map (λ r j → r (f j)) rs

-- Laplace expansion along the first row.
det-first-row : ∀ {n} (A : Matrix (suc n) (suc n)) →
  det A ≈ sum (λ a → ep (toℕ a) * (A Fin.zero a * det (minor a A)))
det-first-row {n} A = begin
  det A
    ≈⟨ weighted-first {d = n} (ε {d = suc n}) (A Fin.zero) (tabulate (λ i → A (Fin.suc i))) ⟩
  sum (λ a → A Fin.zero a * weighted (λ σ → ε (a ∷ σ)) (tabulate (λ i → A (Fin.suc i))))
    ≈⟨ sum-cong-≋ (λ a → trans (*-congˡ (cofactor-term a A))
         (solve 3 (λ x s d → x :* (s :* d) := s :* (x :* d)) refl (A Fin.zero a) (ep (toℕ a)) (det (minor a A)))) ⟩
  sum (λ a → ep (toℕ a) * (A Fin.zero a * det (minor a A))) ∎
