{-# OPTIONS --safe --without-K #-}
-- Calculus of the preorder "every row of B is a combination of the rows of A".
--
-- `Freyd.RelativeImage.Through A B` is ∃U, U·A = B. It is reflexive and transitive, closed under sums,
-- negatives, left multiples and stacking of B, and preserved by multiplication on the right.
-- Over a domain, if T has a right inverse and det Q ≠ 0, then X·(Q·T) = Y·(Q·T) gives X = Y
-- (`cancel-right`, from Q·adj Q = det Q·I).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7; Ch. XIII, §4, Proposition 4.16 (adjugate).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.RowSpanOrder {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; [_,_])
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
import Algebra.Properties.Ring ring as RP
open import Matrix.Base semiring
open import Matrix.Ring ring using (sum-neg)
open import Matrix.BlockCat semiring using (vcat; vcat-·; vcat-cong; vcat-↑ˡ; vcat-↑ʳ)
open import Matrix.Identity semiring using (I-sym)
open import Matrix.IdentityBlocks semiring using (I-same; I-off)
open import Matrix.Determinant R using (det)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.Transpose commutativeSemiring using (·-transpose)
open import Matrix.Adjugate R using (adj; adjugate-diagonal; adjugate-off)
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ·-distribʳ-⊞)
open import Freyd.RingBridge R using (negM)
open import Freyd.RelativeImage R using (Through)

private variable a b k m n p q : ℕ

------------------------------------------------------------------------
-- The preorder

through-refl : {A : Matrix a n} → Through A A
through-refl {A = A} = I , ·-identityˡ A

through-cong : {A : Matrix a n} {B C : Matrix b n} → B ≋ C → Through A B → Through A C
through-cong e (U , f) = U , ≋-trans f e

-- Equal matrices, with explicit arguments so that uses fix the matrices.
through-equal : (A B : Matrix a n) → A ≋ B → Through A B
through-equal A B e = through-cong {A = A} {A} {B} e through-refl

through-trans : {A : Matrix a n} {B : Matrix b n} {C : Matrix p n} → Through A B → Through B C → Through A C
through-trans {A = A} (U , f) (V , g) = V · U , ≋-trans (·-assoc V U A) (≋-trans (·-cong {A = V} ≋-refl f) g)

through-left : {A : Matrix a n} {B : Matrix b n} (V : Matrix p b) → Through A B → Through A (V · B)
through-left V t = through-trans t (V , ≋-refl)

through-right : {A : Matrix a m} {B : Matrix b m} (V : Matrix m n) → Through A B → Through (A · V) (B · V)
through-right {A = A} V (U , f) = U , ≋-trans (≋-sym (·-assoc U A V)) (·-cong {B = V} f ≋-refl)

through-⊞ : {A : Matrix a n} {B C : Matrix b n} → Through A B → Through A C → Through A (B ⊞ C)
through-⊞ {A = A} (U , f) (V , g) = U ⊞ V , ≋-trans (·-distribʳ-⊞ U V A) (⊞-cong f g)

negM-· : (A : Matrix m k) (B : Matrix k n) → negM A · B ≋ negM (A · B)
negM-· {k = k} A B i j = trans (sum-cong-≋ {k} (λ l → sym (RP.-‿distribˡ-* (A i l) (B l j)))) (sum-neg {k} (λ l → A i l * B l j))

·-negM : (A : Matrix m k) (B : Matrix k n) → A · negM B ≋ negM (A · B)
·-negM {k = k} A B i j = trans (sum-cong-≋ {k} (λ l → sym (RP.-‿distribʳ-* (A i l) (B l j)))) (sum-neg {k} (λ l → A i l * B l j))

-- A = X + Y gives A − Y = X.
⊞-move : {A X Y : Matrix m n} → A ≋ X ⊞ Y → A ⊞ negM Y ≋ X
⊞-move e i j = trans (+-congʳ (e i j)) (trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseʳ _)) (+-identityʳ _)))

through-neg : {A : Matrix a n} {B : Matrix b n} → Through A B → Through A (negM B)
through-neg {A = A} (U , f) = negM U , ≋-trans (negM-· U A) (λ i j → -‿cong (f i j))

through-vcat : {A : Matrix a n} {B : Matrix b n} {C : Matrix p n} → Through A B → Through A C → Through A (vcat B C)
through-vcat {A = A} (U , f) (V , g) = vcat U V , ≋-trans (vcat-· U V A) (vcat-cong f g)

through-top : {A : Matrix a n} {B : Matrix b n} {C : Matrix p n} → Through A (vcat B C) → Through A B
through-top {p = p} {B = B} {C} (U , f) = (λ i → U (i ↑ˡ p)) ,
  λ i j → trans (f (i ↑ˡ p) j) (reflexive (vcat-↑ˡ B C i j))

through-bottom : {A : Matrix a n} {B : Matrix b n} {C : Matrix p n} → Through A (vcat B C) → Through A C
through-bottom {b = b} {B = B} {C} (U , f) = (λ i → U (b ↑ʳ i)) ,
  λ i j → trans (f (b ↑ʳ i) j) (reflexive (vcat-↑ʳ B C i j))

------------------------------------------------------------------------
-- Scalar matrices and the adjugate

scalar : Carrier → Matrix n n
scalar d i j = d * I i j

scalar-· : ∀ d (A : Matrix m n) → scalar d · A ≋ (λ i j → d * A i j)
scalar-· {m} d A i j = trans (sum-cong-≋ {m} (λ l → *-assoc d (I i l) (A l j)))
  (trans (sym (*-distribˡ-sum {m} d (λ l → I i l * A l j))) (*-congˡ (·-identityˡ A i j)))

·-scalar : ∀ d (A : Matrix m n) → A · scalar d ≋ (λ i j → d * A i j)
·-scalar {n = n} d A i j = trans (sum-cong-≋ {n} (λ l → swap (A i l) (I l j)))
  (trans (sym (*-distribˡ-sum {n} d (λ l → A i l * I l j))) (*-congˡ (·-identityʳ A i j)))
  where
  swap : ∀ x y → x * (d * y) ≈ d * (x * y)
  swap x y = trans (sym (*-assoc x d y)) (trans (*-congʳ (*-comm x d)) (*-assoc d x y))

scalar-central : ∀ d (A : Matrix m n) → scalar d · A ≋ A · scalar d
scalar-central d A = ≋-trans (scalar-· d A) (≋-sym (·-scalar d A))

-- A·adj A = det A·I.
adjugate-right : (A : Matrix n n) → A · adj A ≋ scalar (det A)
adjugate-right A i k = on (i ≟ k)
  where
  on : Dec (i P.≡ k) → (A · adj A) i k ≈ det A * I i k
  on (yes P.refl) = trans (adjugate-diagonal A i) (sym (trans (*-congˡ (I-same i)) (*-identityʳ _)))
  on (no ne) = trans (adjugate-off A i k ne) (sym (trans (*-congˡ (I-off i k ne)) (zeroʳ _)))

-- det A·I is in the row span of A: it is (adj Aᵀ)ᵀ·A.
adjugate-through : (A : Matrix n n) → Through A (scalar (det A))
adjugate-through A = (adj (A ᵀ)) ᵀ , λ i j →
  trans (sym (·-transpose (A ᵀ) (adj (A ᵀ)) i j))
    (trans (adjugate-right (A ᵀ) j i) (*-cong (det-transpose A) (reflexive (I-sym j i))))

------------------------------------------------------------------------
-- Cancellation over a domain

module Cancellation (integral : ∀ {x y} → x * y ≈ 0# → x ≈ 0# ⊎ y ≈ 0#) where

  cancel-scalar : ∀ {d x y} → ¬ (d ≈ 0#) → d * x ≈ d * y → x ≈ y
  cancel-scalar {d} {x} {y} d≢0 e = RP.x∙y⁻¹≈ε⇒x≈y x y ([ (λ z → ⊥-elim (d≢0 z)) , (λ z → z) ] (integral
    (trans (RP.x[y-z]≈xy-xz d x y) (trans (+-congʳ e) (-‿inverseʳ _)))))

  cancel-right : (Q : Matrix k k) (T : Matrix k n) (Ri : Matrix n k) → T · Ri ≋ I → ¬ (det Q ≈ 0#) →
    {X Y : Matrix m k} → X · (Q · T) ≋ Y · (Q · T) → X ≋ Y
  cancel-right Q T Ri TR nz {X} {Y} e i j = cancel-scalar nz
    (trans (sym (collapse X i j)) (trans (·-cong {B = Ri · adj Q} e ≋-refl i j) (collapse Y i j)))
    where
    inside : (Q · T) · (Ri · adj Q) ≋ scalar (det Q)
    inside = ≋-trans (·-assoc Q T (Ri · adj Q)) (≋-trans (·-cong {A = Q} ≋-refl
      (≋-trans (≋-sym (·-assoc T Ri (adj Q))) (≋-trans (·-cong {B = adj Q} TR ≋-refl) (·-identityˡ (adj Q)))))
      (adjugate-right Q))
    collapse : ∀ X → X · (Q · T) · (Ri · adj Q) ≋ (λ i j → det Q * X i j)
    collapse X = ≋-trans (·-assoc X (Q · T) (Ri · adj Q)) (≋-trans (·-cong {A = X} ≋-refl inside) (·-scalar (det Q) X))
