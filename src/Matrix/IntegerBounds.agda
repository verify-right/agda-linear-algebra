{-# OPTIONS --safe --without-K #-}
-- BC-9: explicit bounds on det and adjugate entries of an integer matrix with |entries| ≤ H.
--
-- Write K = k·H² for a k × k matrix. For H ≥ 1:
--   det-bound  : (det A)² ≤ K^k          (Hadamard, `Matrix.IntegerHadamard.hadamard-ℤ`)
--   adj-bound  : (adj A j i)² ≤ K^k      (adj A j i is the determinant of A with row i replaced
--                                         by the unit row e_j, whose entries are ≤ 1 ≤ H)
-- Squared forms avoid square roots: any a with K^k ≤ a² bounds |det A| and |adj A j i| by a
-- (`sq-bound`).
module Matrix.IntegerBounds where


open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣; _≤_)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; _[_]≔_)
open import Data.Vec.Properties using (tabulate∘lookup; lookup∘update; lookup∘update′; lookup∘tabulate)
open import Algebra.Bundles using (CommutativeRing)
import Arithmetic.IntegerRational as AIR
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Data.Empty using (⊥-elim)
import Data.Fin.Properties as FP
open import Matrix.Determinant ℤP.+-*-commutativeRing using (D; det; Row)
open import Matrix.Adjugate ℤP.+-*-commutativeRing using (adj; unit)
open import Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing) using (Matrix; I; _·_; _ᵀ)
open import Matrix.GramProjector ℤP.+-*-commutativeRing using (gram; projector)
import Matrix.IntegerHadamard as IH
import Matrix.Hadamard ℤP.+-*-commutativeRing AIR.ordered AIR.square-nonneg as HZ
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid ℤP.+-*-commutativeRing) using (sum)

private
  variable k d : ℕ

-- |Σ f| ≤ k·M when every |f l| ≤ M.
sum-abs : (f : Fin k → ℤ) {M : ℕ} → (∀ l → ∣ f l ∣ ℕ.≤ M) → ∣ sum f ∣ ℕ.≤ k ℕ.* M
sum-abs {zero} f bd = z≤n
sum-abs {suc k} f {M} bd = NP.≤-trans (ℤP.∣i+j∣≤∣i∣+∣j∣ (f zero) (sum (λ l → f (suc l))))
  (NP.+-mono-≤ (bd zero) (sum-abs (λ l → f (suc l)) (λ l → bd (suc l))))

i≤∣i∣ : ∀ i → i ≤ + ∣ i ∣
i≤∣i∣ (+ n) = ℤP.≤-refl
i≤∣i∣ ℤ.-[1+ n ] = ℤ.-≤+

-- A row with entries bounded by H has squared norm at most k·H².
dot-bound : (r : Row k) {H : ℕ} → (∀ l → ∣ r l ∣ ℕ.≤ H) → HZ.dot r r ≤ + (k ℕ.* (H ℕ.* H))
dot-bound {k} r {H} bd = ℤP.≤-trans (i≤∣i∣ (HZ.dot r r))
  (ℤ.+≤+ (sum-abs (λ l → r l ℤ.* r l) (λ l → NP.≤-trans (NP.≤-reflexive (ℤP.abs-* (r l) (r l)))
    (NP.*-mono-≤ (bd l) (bd l)))))

-- ‖r₁‖² ⋯ ‖r_d‖² ≤ K^d when each ‖rᵢ‖² ≤ K.
norms-bound : (rs : Vec (Row k) d) {K : ℕ} → (∀ i → HZ.dot (lookup rs i) (lookup rs i) ≤ + K) →
  HZ.norms rs ≤ + (K ^ d)
norms-bound [] bd = ℤ.+≤+ (s≤s z≤n)
norms-bound {d = suc d′} (r ∷ rs) {K} bd = ℤP.≤-trans
  (ℤP.*-monoʳ-≤-nonNeg (HZ.norms rs) {{ℤ.nonNegative (HZ.norms-nonneg rs)}} (bd zero))
  (ℤP.≤-trans (ℤP.*-monoˡ-≤-nonNeg (+ K) (norms-bound rs (λ i → bd (suc i))))
    (ℤP.≤-reflexive (P.sym (ℤP.pos-* K (K ^ d′)))))

-- D rs = det (lookup rs).
D-hadamard : (rs : Vec (Row k) k) → D rs ℤ.* D rs ≤ HZ.norms rs
D-hadamard rs = P.subst₂ (λ a b → a ℤ.* a ≤ b) (P.cong D (tabulate∘lookup rs)) (P.cong HZ.norms (tabulate∘lookup rs))
  (IH.hadamard-ℤ (lookup rs))

-- (D rs)² ≤ K^k when every row has entries bounded by H, K = k·H².
D-bound : (rs : Vec (Row k) k) {H : ℕ} → (∀ i l → ∣ lookup rs i l ∣ ℕ.≤ H) →
  D rs ℤ.* D rs ≤ + ((k ℕ.* (H ℕ.* H)) ^ k)
D-bound rs bd = ℤP.≤-trans (D-hadamard rs) (norms-bound rs (λ i → dot-bound (lookup rs i) (bd i)))

det-bound : (A : Matrix k k) {H : ℕ} → (∀ i j → ∣ A i j ∣ ℕ.≤ H) →
  det A ℤ.* det A ≤ + ((k ℕ.* (H ℕ.* H)) ^ k)
det-bound A bd = D-bound (tabulate A) (λ i l → P.subst (λ x → ∣ x l ∣ ℕ.≤ _) (P.sym (lookup∘tabulate A i)) (bd i l))

-- Entries of the identity matrix have absolute value at most 1.
I-bound : ∀ {n} (j l : Fin n) → ∣ I j l ∣ ℕ.≤ 1
I-bound zero zero = NP.≤-refl
I-bound zero (suc l) = z≤n
I-bound (suc j) zero = z≤n
I-bound (suc j) (suc l) = I-bound j l

-- Cofactors: adj A j i is D of A with row i replaced by the unit row e_j.
adj-bound : (A : Matrix k k) {H : ℕ} → 1 ℕ.≤ H → (∀ i j → ∣ A i j ∣ ℕ.≤ H) → ∀ j i →
  adj A j i ℤ.* adj A j i ≤ + ((k ℕ.* (H ℕ.* H)) ^ k)
adj-bound {k} A {H} 1≤H bd j i = D-bound (tabulate A [ i ]≔ unit j) rows
  where
  rows : ∀ m l → ∣ lookup (tabulate A [ i ]≔ unit j) m l ∣ ℕ.≤ H
  rows m l with m FP.≟ i
  ... | yes P.refl = P.subst (λ x → ∣ x l ∣ ℕ.≤ H) (P.sym (lookup∘update m (tabulate A) (unit j))) (NP.≤-trans (I-bound j l) 1≤H)
  ... | no m≢i = P.subst (λ x → ∣ x l ∣ ℕ.≤ H)
    (P.sym (P.trans (lookup∘update′ m≢i (tabulate A) (unit j)) (lookup∘tabulate A m))) (bd m l)

square-abs : ∀ x → x ℤ.* x ≡ + (∣ x ∣ ℕ.* ∣ x ∣)
square-abs (+ n) = P.sym (ℤP.pos-* n n)
square-abs ℤ.-[1+ n ] = refl

-- x² ≤ N ≤ a² implies |x| ≤ a.
sq-bound : ∀ (x : ℤ) {a N : ℕ} → x ℤ.* x ≤ + N → N ℕ.≤ a ℕ.* a → ∣ x ∣ ℕ.≤ a
sq-bound x {a} {N} h le with ∣ x ∣ NP.≤? a
... | yes ok = ok
... | no ¬ok = ⊥-elim (NP.<⇒≱ (NP.*-mono-< a<x a<x)
      (NP.≤-trans (ℤP.drop‿+≤+ (P.subst (_≤ + N) (square-abs x) h)) le))
  where a<x = NP.≰⇒> ¬ok

-- Product of bounded matrices: |(A·B) i j| ≤ k·(a·b).
product-bound : ∀ {m n} (A : Matrix m k) (B : Matrix k n) {a b : ℕ} →
  (∀ i l → ∣ A i l ∣ ℕ.≤ a) → (∀ l j → ∣ B l j ∣ ℕ.≤ b) → ∀ i j → ∣ (A · B) i j ∣ ℕ.≤ k ℕ.* (a ℕ.* b)
product-bound A B ba bb i j = sum-abs (λ l → A i l ℤ.* B l j)
  (λ l → NP.≤-trans (NP.≤-reflexive (ℤP.abs-* (A i l) (B l j))) (NP.*-mono-≤ (ba i l) (bb l j)))

-- Gram entries: |BᵀB a b| ≤ n·H².
gram-bound : ∀ {n r} (B : Matrix n r) {H : ℕ} → (∀ i j → ∣ B i j ∣ ℕ.≤ H) → ∀ a b →
  ∣ gram B a b ∣ ℕ.≤ n ℕ.* (H ℕ.* H)
gram-bound B bd = product-bound (B ᵀ) B (λ a l → bd l a) bd

-- Projector Q = B·adj(BᵀB)·Bᵀ for |B| ≤ H (n·H² ≥ 1) and a with (r·(n·H²)²)^r ≤ a²:
-- |Q i j| ≤ r·((r·(H·a))·H).
projector-bound : ∀ {n r} (B : Matrix n r) {H a : ℕ} → 1 ℕ.≤ n ℕ.* (H ℕ.* H) →
  (r ℕ.* ((n ℕ.* (H ℕ.* H)) ℕ.* (n ℕ.* (H ℕ.* H)))) ^ r ℕ.≤ a ℕ.* a →
  (∀ i j → ∣ B i j ∣ ℕ.≤ H) → ∀ i j → ∣ projector B i j ∣ ℕ.≤ r ℕ.* ((r ℕ.* (H ℕ.* a)) ℕ.* H)
projector-bound {n} {r} B {H} {a} 1≤K le bd i j =
  product-bound (B · adj (gram B)) (B ᵀ) (product-bound B (adj (gram B)) bd adjb) (λ l m → bd m l) i j
  where
  adjb : ∀ x y → ∣ adj (gram B) x y ∣ ℕ.≤ a
  adjb x y = sq-bound (adj (gram B) x y) (adj-bound (gram B) 1≤K (gram-bound B bd) x y) le
