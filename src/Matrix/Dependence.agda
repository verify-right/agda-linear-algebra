{-# OPTIONS --safe --without-K #-}
-- Over a field with decidable equality, more rows than columns forces a linear dependence among the rows.
--
-- `dependent`: for A with m rows and n < m columns there is a nonzero x with Σᵢ xᵢ·Aᵢⱼ = 0 for every column j.
-- Proof by induction on n. If row 0 is zero, x = e₀. Otherwise pick a nonzero entry a = A₀ₚ, subtract cᵢ = Aᵢₚ/a times
-- row 0 from every other row and delete column p; the m − 1 remaining rows have n − 1 columns, so the induction hypothesis
-- gives y, and x = (−Σ yᵢcᵢ, y) works.
-- This is the exchange step behind invariance of dimension (every basis of Kⁿ has n elements) for a general field.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (Theorem 3.1: n+1 vectors in a space spanned by n
-- vectors are linearly dependent).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂; _×_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?)
module Matrix.Dependence {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)))
  where

open CommutativeRing K
open import Data.Fin.Base using (Fin; punchIn; punchOut)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (any?; _≟_; punchOut-punchIn; punchIn-punchOut)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)
open import Ring.IntegerSolver K using (solve; _:=_; _:+_; _:*_; :-_; con)

Nonzero : ∀ {m} → (Fin m → Carrier) → Set _
Nonzero x = ∃ λ i → ¬ x i ≈ 0#

-- x is a dependence among the rows of A.
Dep : ∀ {m n} → Matrix m n → (Fin m → Carrier) → Set _
Dep {m} A x = ∀ j → sum {m} (λ i → x i * A i j) ≈ 0#

-- The unit vector e₀ is a dependence when row 0 is zero.
zero-row : ∀ {m n} (A : Matrix (suc m) n) → (∀ j → A Fin.zero j ≈ 0#) → ∃ λ x → Nonzero x × Dep A x
zero-row {m} A z = (λ i → I Fin.zero i) , (Fin.zero , nz1) , λ j → trans (delta-left Fin.zero (λ i → A i j)) (z j)

-- One elimination step: from a dependence among the reduced rows, build one among the rows of A.
pivot : ∀ {m n} (A : Matrix (suc m) (suc n)) (p : Fin (suc n)) → ¬ A Fin.zero p ≈ 0# →
  (∀ (B : Matrix m n) → ∃ λ y → Nonzero y × Dep B y) → ∃ λ x → Nonzero x × Dep A x
pivot {m} {n} A p nzp ih = x , (Fin.suc i₀ , nzy) , dep
  where
  b = proj₁ (inv (A Fin.zero p) nzp)
  ab : A Fin.zero p * b ≈ 1#
  ab = proj₂ (inv (A Fin.zero p) nzp)
  cc : Fin m → Carrier
  cc i = A (Fin.suc i) p * b
  A′ : Matrix m n
  A′ i j = A (Fin.suc i) (punchIn p j) + - (cc i * A Fin.zero (punchIn p j))
  res = ih A′
  y = proj₁ res
  i₀ = proj₁ (proj₁ (proj₂ res))
  nzy = proj₂ (proj₁ (proj₂ res))
  dy = proj₂ (proj₂ res)
  x : Fin (suc m) → Carrier
  x Fin.zero = sum {m} (λ i → - (y i * cc i))
  x (Fin.suc i) = y i

  -- the combination Σ xᵢ Aᵢⱼ equals Σ yᵢ (reduced entry), for every column j
  expand : ∀ j → sum {suc m} (λ i → x i * A i j) ≈ sum {m} (λ i → y i * (A (Fin.suc i) j + - (cc i * A Fin.zero j)))
  expand j = trans (+-cong (*-distribʳ-sum {m} (A Fin.zero j) (λ i → - (y i * cc i))) refl)
    (trans (+-comm _ _) (trans (sym (∑-distrib-+ {m} _ _)) (sym (sum-cong-≋ {m} term))))
    where
    term : ∀ i → y i * (A (Fin.suc i) j + - (cc i * A Fin.zero j)) ≈ y i * A (Fin.suc i) j + (- (y i * cc i)) * A Fin.zero j
    term i = solve 4 (λ y a c z → y :* (a :+ :- (c :* z)) := y :* a :+ (:- (y :* c)) :* z) refl (y i) (A (Fin.suc i) j) (cc i) (A Fin.zero j)

  -- column p vanishes after the reduction
  pivot-col : ∀ i → A (Fin.suc i) p + - (cc i * A Fin.zero p) ≈ 0#
  pivot-col i = trans (+-cong refl (-‿cong (trans (solve 3 (λ s b a → (s :* b) :* a := s :* (a :* b)) refl (A (Fin.suc i) p) b (A Fin.zero p))
    (trans (*-cong refl ab) (*-identityʳ _))))) (-‿inverseʳ _)

  dep : Dep A x
  dep j with j ≟ p
  ... | yes P.refl = trans (expand j) (trans (sum-cong-≋ {m} (λ i → trans (*-cong refl (pivot-col i)) (zeroʳ _))) (sum-zero m))
  ... | no ne = trans (expand j) (P.subst (λ t → sum {m} (λ i → y i * (A (Fin.suc i) t + - (cc i * A Fin.zero t))) ≈ 0#) eq (dy j′))
    where
    p≢j : ¬ p P.≡ j
    p≢j e = ne (P.sym e)
    j′ : Fin n
    j′ = punchOut p≢j
    eq : punchIn p j′ P.≡ j
    eq = punchIn-punchOut p≢j

dependent : ∀ {m n} (A : Matrix m n) → n ℕ.< m → ∃ λ x → Nonzero x × Dep A x
dependent {suc m} {zero} A _ = (λ i → I Fin.zero i) , (Fin.zero , nz1) , λ ()
dependent {suc m} {suc n} A (s≤s lt) with any? (λ j → ¬? (zero? (A Fin.zero j)))
... | yes (p , nzp) = pivot A p nzp (λ B → dependent B lt)
... | no allzero = zero-row A λ j → row-zero j (zero? (A Fin.zero j))
  where
  row-zero : ∀ j → Dec (A Fin.zero j ≈ 0#) → A Fin.zero j ≈ 0#
  row-zero j (yes e) = e
  row-zero j (no ne) = ⊥-elim (allzero (j , λ e → ne (e)))
