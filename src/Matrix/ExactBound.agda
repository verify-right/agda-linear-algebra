{-# OPTIONS --safe --without-K #-}
-- Dimension bound from middle exactness: if every x ∈ Kᵇ with x·G = 0 lies in the row space of F, then b ≤ a + c.
--
-- F : a × b and G : b × c are matrices over a field with decidable equality; vectors are rows, x·G = Σᵢ xᵢ·Gᵢⱼ.
-- This is the inequality dim B ≤ dim A + dim C for K^a → K^b → K^c exact in the middle. Proof by induction on c.
-- c = 0: every x lies in the row space of F, so e₁,…,e_b are combinations of the a rows of F; the matrix W of
-- coefficients has b rows and a columns, and b > a would give x ≠ 0 with x·W = 0, whence x = x·W·F = 0 (`Matrix.Dependence`).
-- c + 1, first column of G zero: drop it and apply the hypothesis for c. Otherwise pivot on a nonzero entry
-- G_{i₀,0}: eliminate column 0 from the other rows, delete row i₀ of G and column i₀ of F. A dependence x″ of the reduced
-- problem lifts to x with x·G = 0 (the lifting of `Matrix.Dependence.pivot`), so x = w·F and x″ = w·F″;
-- the reduced sequence is again exact with b − 1 in place of b.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (invariance of dimension, rank–nullity).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂; _×_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?)
module Matrix.ExactBound {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)))
  where

open CommutativeRing K
open import Data.Fin.Base using (Fin; punchIn; punchOut)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (any?; _≟_; punchOut-punchIn; punchInᵢ≢i; punchIn-injective; punchIn-punchOut)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+; sum-remove)
open import Ring.IntegerSolver K using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Matrix.Dependence K zero? inv nz1 using (dependent; Nonzero)

-- x·G = 0
Annihilates : ∀ {b c} → Matrix b c → (Fin b → Carrier) → Set _
Annihilates {b} G x = ∀ j → sum {b} (λ i → x i * G i j) ≈ 0#

-- x is a combination of the rows of F
InRows : ∀ {a b} → Matrix a b → (Fin b → Carrier) → Set _
InRows {a} F x = ∃ λ (w : Fin a → Carrier) → ∀ i → x i ≈ sum {a} (λ k → w k * F k i)

-- exactness in the middle
Exact : ∀ {a b c} → Matrix a b → Matrix b c → Set _
Exact F G = ∀ x → Annihilates G x → InRows F x

-- A row vector as a 1 × b matrix.
row : ∀ {b} → (Fin b → Carrier) → Matrix 1 b
row x _ i = x i

·-zeroˡ : ∀ {m k n} (A : Matrix k n) → (O {m} {k}) · A ≋ O
·-zeroˡ {k = k} A i j = trans (sum-cong-≋ {k} (λ l → zeroˡ _)) (sum-zero k)

-- Case c = 0: if every x lies in the row space of F, then b ≤ a.
base : ∀ {a b} (F : Matrix a b) (G : Matrix b 0) → Exact F G → b ℕ.≤ a
base {a} {b} F G ex with b NP.≤? a
... | yes le = le
... | no ¬le with dependent W (NP.≰⇒> ¬le)
  where
  W : Matrix b a
  W i k = proj₁ (ex (λ l → I i l) (λ ())) k
... | x , (i₀ , nz) , dep = ⊥-elim (nz (trans (sym (≋X i₀)) (zero-row i₀)))
  where
  W : Matrix b a
  W i k = proj₁ (ex (λ l → I i l) (λ ())) k
  WF : W · F ≋ I
  WF i l = sym (proj₂ (ex (λ l → I i l) (λ ())) l)
  XW : row x · W ≋ O
  XW _ k = dep k
  ≋X : ∀ i → (row x · I) Fin.zero i ≈ x i
  ≋X i = delta-right i x
  zero-row : ∀ i → (row x · I) Fin.zero i ≈ 0#
  zero-row i = trans (·-cong {A = row x} {A′ = row x} {B = I} {B′ = W · F} (λ _ _ → refl) (≋-sym {A = W · F} {B = I} WF) Fin.zero i)
    (trans (≋-sym (·-assoc (row x) W F) Fin.zero i)
      (trans (·-cong {A = row x · W} {A′ = O} {B = F} {B′ = F} XW (λ _ _ → refl) Fin.zero i) (·-zeroˡ {1} F Fin.zero i)))

-- Extend v : Fin n → K to Fin (suc n) by x0 at the position i0.
liftAt : ∀ {n} (i0 : Fin (suc n)) → Carrier → (Fin n → Carrier) → Fin (suc n) → Carrier
liftAt i0 x0 v i with i0 ≟ i
... | yes _ = x0
... | no ne = v (punchOut ne)

liftAt-i0 : ∀ {n} (i0 : Fin (suc n)) x0 (v : Fin n → Carrier) → liftAt i0 x0 v i0 ≈ x0
liftAt-i0 i0 x0 v with i0 ≟ i0
... | yes _ = refl
... | no ne = ⊥-elim (ne P.refl)

liftAt-punch : ∀ {n} (i0 : Fin (suc n)) x0 (v : Fin n → Carrier) j → liftAt i0 x0 v (punchIn i0 j) ≈ v j
liftAt-punch i0 x0 v j with i0 ≟ punchIn i0 j
... | yes e = ⊥-elim (punchInᵢ≢i i0 j (P.sym e))
... | no ne = P.subst (λ t → v t ≈ v j) (P.sym (punchIn-injective i0 _ _ (punchIn-punchOut ne))) refl

-- Σ (−fᵢmᵢ)·z + Σ fᵢhᵢ = Σ fᵢ(hᵢ − mᵢz): the elimination identity used to lift a dependence.
combine : ∀ {n} (f h m : Fin n → Carrier) z →
  sum {n} (λ i → - (f i * m i)) * z + sum {n} (λ i → f i * h i) ≈ sum {n} (λ i → f i * (h i + - (m i * z)))
combine {n} f h m z = trans (+-cong (*-distribʳ-sum {n} z (λ i → - (f i * m i))) refl)
  (trans (+-comm _ _) (trans (sym (∑-distrib-+ {n} _ _)) (sym (sum-cong-≋ {n} term))))
  where
  term : ∀ i → f i * (h i + - (m i * z)) ≈ f i * h i + (- (f i * m i)) * z
  term i = solve 4 (λ f h m z → f :* (h :+ :- (m :* z)) := f :* h :+ (:- (f :* m)) :* z) refl (f i) (h i) (m i) z

sum-zeros : ∀ n (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum {n} f ≈ 0#
sum-zeros n f z = trans (sum-cong-≋ {n} z) (sum-zero n)

-- Reduced problem after pivoting on G i₀ 0 ≠ 0: delete row i₀ of G (after eliminating column 0) and column i₀ of F.
mult : ∀ {b c} (G : Matrix (suc b) (suc c)) (i0 : Fin (suc b)) → ¬ G i0 Fin.zero ≈ 0# → Fin b → Carrier
mult G i0 nzp i = G (punchIn i0 i) Fin.zero * proj₁ (inv (G i0 Fin.zero) nzp)

redF : ∀ {a b} → Matrix a (suc b) → Fin (suc b) → Matrix a b
redF F i0 k i = F k (punchIn i0 i)

redG : ∀ {b c} (G : Matrix (suc b) (suc c)) (i0 : Fin (suc b)) → ¬ G i0 Fin.zero ≈ 0# → Matrix b c
redG G i0 nzp i j = G (punchIn i0 i) (Fin.suc j) + - (mult G i0 nzp i * G i0 (Fin.suc j))

pivot-kill : ∀ {b c} (G : Matrix (suc b) (suc c)) (i0 : Fin (suc b)) (nzp : ¬ G i0 Fin.zero ≈ 0#) i →
  G (punchIn i0 i) Fin.zero + - (mult G i0 nzp i * G i0 Fin.zero) ≈ 0#
pivot-kill G i0 nzp i = trans (+-cong refl (-‿cong (trans
  (solve 3 (λ s b a → (s :* b) :* a := s :* (a :* b)) refl (G (punchIn i0 i) Fin.zero) (proj₁ (inv (G i0 Fin.zero) nzp)) (G i0 Fin.zero))
  (trans (*-cong refl (proj₂ (inv (G i0 Fin.zero) nzp))) (*-identityʳ _))))) (-‿inverseʳ _)

pivotStep : ∀ {a b c} (F : Matrix a (suc b)) (G : Matrix (suc b) (suc c)) (i0 : Fin (suc b)) (nzp : ¬ G i0 Fin.zero ≈ 0#) →
  Exact F G → Exact (redF F i0) (redG G i0 nzp)
pivotStep {a} {b} {c} F G i0 nzp ex x″ ann = w , λ i → trans (sym (liftAt-punch i0 x0 x″ i)) (eq (punchIn i0 i))
  where
  mm : Fin b → Carrier
  mm = mult G i0 nzp
  x0 : Carrier
  x0 = sum {b} (λ i → - (x″ i * mm i))
  x : Fin (suc b) → Carrier
  x = liftAt i0 x0 x″
  split : ∀ j → sum {suc b} (λ i → x i * G i j) ≈ x0 * G i0 j + sum {b} (λ i → x″ i * G (punchIn i0 i) j)
  split j = trans (sum-remove {i = i0} (λ i → x i * G i j))
    (+-cong (*-cong (liftAt-i0 i0 x0 x″) refl) (sum-cong-≋ {b} (λ i → *-cong (liftAt-punch i0 x0 x″ i) refl)))
  full : ∀ j → sum {suc b} (λ i → x i * G i j) ≈ sum {b} (λ i → x″ i * (G (punchIn i0 i) j + - (mm i * G i0 j)))
  full j = trans (split j) (combine x″ (λ i → G (punchIn i0 i) j) mm (G i0 j))
  ann-x : Annihilates G x
  ann-x Fin.zero = trans (full Fin.zero) (trans (sum-cong-≋ {b} (λ i → trans (*-cong refl (pivot-kill G i0 nzp i)) (zeroʳ _))) (sum-zero b))
  ann-x (Fin.suc j) = trans (full (Fin.suc j)) (ann j)
  w : Fin a → Carrier
  w = proj₁ (ex x ann-x)
  eq : ∀ i → x i ≈ sum {a} (λ k → w k * F k i)
  eq = proj₂ (ex x ann-x)

-- Middle exactness bounds the dimension.
exact-bound : ∀ {a b c} (F : Matrix a b) (G : Matrix b c) → Exact F G → b ℕ.≤ a ℕ.+ c
exact-bound {a} {b} {zero} F G ex = NP.≤-trans (base F G ex) (NP.≤-reflexive (P.sym (NP.+-identityʳ a)))
exact-bound {b = zero} F G ex = ℕ.z≤n
exact-bound {a} {suc b} {suc c} F G ex with any? (λ i → ¬? (zero? (G i Fin.zero)))
... | yes (i0 , nzp) = NP.≤-trans (ℕ.s≤s (exact-bound (redF F i0) (redG G i0 nzp) (pivotStep F G i0 nzp ex)))
                         (NP.≤-reflexive (P.sym (NP.+-suc a c)))
... | no allzero = NP.≤-trans (exact-bound F G′ ex′) (NP.+-monoʳ-≤ a (NP.n≤1+n c))
  where
  G′ : Matrix (suc b) c
  G′ i j = G i (Fin.suc j)
  col0 : ∀ i → G i Fin.zero ≈ 0#
  col0 i = by (zero? (G i Fin.zero))
    where
    by : Dec (G i Fin.zero ≈ 0#) → G i Fin.zero ≈ 0#
    by (yes e) = e
    by (no ne) = ⊥-elim (allzero (i , ne))
  ex′ : Exact F G′
  ex′ x ann = ex x ann-all
    where
    ann-all : Annihilates G x
    ann-all Fin.zero = sum-zeros (suc b) (λ i → x i * G i Fin.zero) (λ i → trans (*-cong refl (col0 i)) (zeroʳ _))
    ann-all (Fin.suc j) = ann j
