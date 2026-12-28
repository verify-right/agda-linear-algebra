{-# OPTIONS --safe --without-K #-}
-- Monotonicity of determinantal rank over ℚ under multiplication.
--
-- By Cauchy–Binet (`Matrix.Compound.minor-product`) every d × d minor of A·B
-- is a sum of products minor A I K * minor B K J. If all d × d minors of A
-- vanish, so do those of A·B (`vanish-left`); likewise for B (`vanish-right`).
-- Hence rk(A·B) ≤ rk A and rk(A·B) ≤ rk B (`rank-mul-left`, `rank-mul-right`),
-- and rk(L·A·R) ≤ rk A (`mono`). With a one-sided inverse of L and of R the
-- rank is invariant (`invariant`). Reindexing A ↦ A∘(f,g) is multiplication by
-- the 0/1 matrices of f and g (`reindex-product`), so its rank is at most rk A
-- (`rank-reindex`).
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chapter I, §2
-- (Binet–Cauchy formula) and Chapter I, §3 (rank).
module Arithmetic.RationalRankMono where

open import Data.Nat.Base using (ℕ; _≤_; _<_)
open import Data.Nat.Properties using (≤-antisym; <⇒≱; ≰⇒>; _≤?_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; map; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; I; ·-assoc; ·-identityˡ; ·-identityʳ; ·-cong; ≋-refl; ≋-sym; ≋-trans)
open import Matrix.Selection (CommutativeRing.semiring Q.+-*-commutativeRing) using (rowsAt; colsAt; select)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; det-cong; box; box-const-zero; box-cong)
open import Matrix.CauchyBinet Q.+-*-commutativeRing using (restrict; increasing-weight)
import Matrix.Compound Q.+-*-commutativeRing as C
open import Arithmetic.RationalRank using (Rank; rank)

private
  variable m n p q : ℕ

-- All k × k minors of A vanish, at arbitrary index functions.
Vanish : ∀ {m n} → ℕ → Matrix m n → Set
Vanish {m} {n} k A = ∀ (i : Fin k → Fin m) (j : Fin k → Fin n) → det (λ a b → A (i a) (j b)) ≡ 0ℚ

module _ where
  -- the word minor is the determinant of the selected submatrix
  bridge : ∀ {m n d} (A : Matrix m n) (I : Vec (Fin m) d) (J : Vec (Fin n) d) →
    C.minor A I J ≡ det (λ a b → A (lookup I a) (lookup J b))
  bridge A I J = C.minor-det A I J

  bridge′ : ∀ {m n d} (A : Matrix m n) (i : Fin d → Fin m) (j : Fin d → Fin n) →
    det (λ a b → A (i a) (j b)) ≡ C.minor A (tabulate i) (tabulate j)
  bridge′ {d = d} A i j = trans (det-cong {d} e) (sym (bridge A (tabulate i) (tabulate j)))
    where
    e : (λ a b → A (i a) (j b)) ≋ (λ a b → A (lookup (tabulate i) a) (lookup (tabulate j) b))
    e a b = cong₂′ (lookup∘tabulate i a) (lookup∘tabulate j b)
      where
      cong₂′ : ∀ {x x′ y y′} → x′ ≡ x → y′ ≡ y → A x y ≡ A x′ y′
      cong₂′ refl refl = refl

  Σinc-zero : ∀ {n d} (F : Vec (Fin n) d → ℚ) → (∀ K → F K ≡ 0ℚ) → C.Σinc F ≡ 0ℚ
  Σinc-zero {n} {d} F z = trans (box-cong {m = n} {d = d} {F = λ S → increasing-weight S * F S} {G = λ _ → 0ℚ} pf)
                                (box-const-zero {m = n} {d = d})
    where
    pf : ∀ S → increasing-weight S * F S ≡ 0ℚ
    pf S = trans (cong (increasing-weight S *_) (z S)) (Q.*-zeroʳ (increasing-weight S))

vanish-left : ∀ {m p n} k (A : Matrix m p) (B : Matrix p n) → Vanish k A → Vanish k (A · B)
vanish-left {n = n} k A B v i j = trans (bridge′ (A · B) i j)
  (trans (C.minor-product A B (tabulate i) (tabulate j)) (Σinc-zero {d = k} (λ K → C.minor A (tabulate i) K * C.minor B K (tabulate j)) term-zero))
  where
  term-zero : ∀ K → C.minor A (tabulate i) K * C.minor B K (tabulate j) ≡ 0ℚ
  term-zero K = trans (cong (_* C.minor B K (tabulate j))
    (trans (bridge A (tabulate i) K) (v (lookup (tabulate i)) (lookup K)))) (Q.*-zeroˡ (C.minor B K (tabulate j)))

vanish-right : ∀ {m p n} k (A : Matrix m p) (B : Matrix p n) → Vanish k B → Vanish k (A · B)
vanish-right k A B v i j = trans (bridge′ (A · B) i j)
  (trans (C.minor-product A B (tabulate i) (tabulate j)) (Σinc-zero {d = k} (λ K → C.minor A (tabulate i) K * C.minor B K (tabulate j)) term-zero))
  where
  term-zero : ∀ K → C.minor A (tabulate i) K * C.minor B K (tabulate j) ≡ 0ℚ
  term-zero K = trans (cong (C.minor A (tabulate i) K *_)
    (trans (bridge B K (tabulate j)) (v (lookup K) (lookup (tabulate j))))) (Q.*-zeroʳ (C.minor A (tabulate i) K))

-- A rank-r matrix has vanishing minors above size r.
vanish-above : ∀ {m n r k} (A : Matrix m n) → Rank A r → r < k → Vanish k A
vanish-above A (rank _ max) r<k i j with det (λ a b → A (i a) (j b)) Q.≟ 0ℚ
... | yes z = z
... | no nz = ⊥-elim (<⇒≱ r<k (max i j nz))

-- A matrix with a nonzero k × k minor has no vanishing k-minors.
nonvanish : ∀ {m n k} {A : Matrix m n} → Rank A k → ¬ Vanish k A
nonvanish (rank (i , j , nz) _) v = nz (v i j)

-- A rank-r matrix cannot have a rank > r matrix whose minors all come from it.
private
  above : ∀ {m n r s} (A : Matrix m n) → Rank A r → ¬ (s ≤ r) → Vanish s A
  above A ra ¬le = vanish-above A ra (≰⇒> ¬le)

-- The rank of a product is at most the rank of either factor.
rank-mul-left : ∀ {m p n r s} (A : Matrix m p) (B : Matrix p n) →
  Rank A r → Rank (A · B) s → s ≤ r
rank-mul-left {r = r} {s} A B ra rab with s ≤? r
... | yes le = le
... | no ¬le = ⊥-elim (nonvanish rab (vanish-left s A B (above A ra ¬le)))

rank-mul-right : ∀ {m p n r s} (A : Matrix m p) (B : Matrix p n) →
  Rank B r → Rank (A · B) s → s ≤ r
rank-mul-right {r = r} {s} A B rb rab with s ≤? r
... | yes le = le
... | no ¬le = ⊥-elim (nonvanish rab (vanish-right s A B (above B rb ¬le)))

-- Eto Def 3.2 (`mono`): rk(L·A·R) ≤ rk A for rectangular L, R.
mono : ∀ {m p q n r s} (L : Matrix m p) (A : Matrix p q) (R : Matrix q n) →
  Rank A r → Rank ((L · A) · R) s → s ≤ r
mono {r = r} {s} L A R ra rlar with s ≤? r
... | yes le = le
... | no ¬le = ⊥-elim (nonvanish rlar (vanish-left s (L · A) R (vanish-right s L A (above A ra ¬le))))

-- Rank depends only on entries.
rank-cong : ∀ {m n r} {A B : Matrix m n} → A ≋ B → Rank A r → Rank B r
rank-cong {A = A} {B} e (rank (i , j , nz) max) =
  rank (i , j , λ z → nz (trans (det-cong (λ a b → e (i a) (j b))) z))
       (λ u v nz′ → max u v (λ z → nz′ (trans (det-cong (λ a b → sym (e (u a) (v b)))) z)))

------------------------------------------------------------------------
-- Invariance under invertible factors

-- With one-sided inverses of L and R, the rank of L·A·R is the rank of A.
invariant : ∀ {m m′ n n′ r s} (L : Matrix m′ m) (L′ : Matrix m m′) (A : Matrix m n)
  (R : Matrix n n′) (R′ : Matrix n′ n) → L′ · L ≋ I → R · R′ ≋ I →
  Rank A r → Rank ((L · A) · R) s → r ≡ s
invariant {m′ = m′} {n′ = n′} L L′ A R R′ li ri ra rx = ≤-antisym r≤s s≤r
  where
  s≤r = mono L A R ra rx
  X : Matrix m′ n′
  X = (L · A) · R
  step₁ : L′ · X ≋ A · R
  step₁ = ≋-trans (·-cong {A = L′} {A′ = L′} {B = X} {B′ = L · (A · R)} ≋-refl (·-assoc L A R))
          (≋-trans (≋-sym (·-assoc L′ L (A · R)))
          (≋-trans (·-cong {A = L′ · L} {A′ = I} {B = A · R} {B′ = A · R} li ≋-refl) (·-identityˡ (A · R))))
  step₂ : (A · R) · R′ ≋ A
  step₂ = ≋-trans (·-assoc A R R′)
          (≋-trans (·-cong {A = A} {A′ = A} {B = R · R′} {B′ = I} ≋-refl ri) (·-identityʳ A))
  A≋ : A ≋ (L′ · X) · R′
  A≋ = ≋-sym (≋-trans (·-cong {A = L′ · X} {A′ = A · R} {B = R′} {B′ = R′} step₁ ≋-refl) step₂)
  r≤s = mono L′ ((L · A) · R) R′ rx (rank-cong A≋ ra)

------------------------------------------------------------------------
-- Reindexing

-- Reindexing (duplicating, dropping, permuting rows and columns) does not increase rank.
rank-reindex : ∀ {m n m′ n′ r s} (f : Fin m′ → Fin m) (g : Fin n′ → Fin n) (A : Matrix m n) →
  Rank A r → Rank (λ i j → A (f i) (g j)) s → s ≤ r
rank-reindex f g A ra rs = mono (rowsAt f) A (colsAt g) ra
  (rank-cong (≋-sym (select f A g)) rs)
