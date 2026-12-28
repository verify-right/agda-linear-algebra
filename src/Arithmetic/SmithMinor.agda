{-# OPTIONS --safe --without-K #-}
-- The divisibility step of Arithmetic Tensor Geometry Done Right,
-- Theorem 13.3. Factor through a square matrix of the pivot size.
module Arithmetic.SmithMinor where

open import Data.Nat.Base using (ℕ; suc; zero)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-refl; ∣n⇒∣m*n; ∣m⇒∣m*n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Selection (CommutativeRing.semiring Z.+-*-commutativeRing) using (rowsAt; colsAt; select)
open import Matrix.Corner Z.+-*-commutativeRing using (corner; corner-·; corner-cong; corner-I)
open import Matrix.Equivalence Z.+-*-commutativeRing using (right-factor; right-invertible; inverse; left)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-mul; det-cong)
open import Matrix.Determinant.Block Z.+-*-commutativeRing using (det-block)
open import Integer.Smith using (∣-sum; Result; Smith; no-rows; no-cols; zeros; pivot)
open import Arithmetic.Saturation using (Split; pivots; diagonal; from-result)
open import Arithmetic.MatrixIndex using (index)

-- The left factor and its retraction already come from saturation.
record Core {r n} (F : Matrix r n) (d : ℕ) : Set where
  constructor core
  field
    D : Matrix r r
    W : Matrix r n
    V : Matrix n r
    section : W · V ≋ I
    factor : D · W ≋ F
    product : det D ≡ + d

private
  empty : ∀ {n} {F : Matrix 0 n} → Core F 1
  empty = core O O O (λ ()) (λ ()) refl

  extend : ∀ {r n h} {F : Matrix r n} d → Core F h →
    Core (corner (+ suc d) F) (Data.Nat.Base._*_ (suc d) h)
  extend {h = h} d (core D W V sec fac prod) =
    core (corner (+ suc d) D) (corner (+ 1) W) (corner (+ 1) V)
      (≋-trans (corner-· (+ 1) (+ 1) W V) (≋-trans (corner-cong refl sec) corner-I))
      (≋-trans (corner-· (+ suc d) (+ 1) D W) (corner-cong (Z.*-identityʳ _) fac))
      (trans (det-block (corner (+ suc d) D) (λ i → refl))
        (trans (cong (+ suc d *_) prod) (sym (Z.pos-* (suc d) h))))

  diagonal-core : ∀ {m n} {D : Matrix m n} (s : Smith D) →
    Core (Split.F (diagonal s)) (index s)
  diagonal-core (no-rows _) = empty
  diagonal-core (no-cols _) = empty
  diagonal-core (zeros _ _) = empty
  diagonal-core (pivot d D e dv s) = extend d (diagonal-core s)

  change : ∀ {r n h} {F : Matrix r n} {U T : Matrix n n} →
    T · U ≋ I → Core F h → Core (F · T) h
  change {U = U} {T} eq (core D W V sec fac prod) =
    core D (W · T) (U · V)
      (≋-trans (≋-sym (·-assoc (W · T) U V))
        (≋-trans (·-cong {B = V} (≋-trans (·-assoc W T U)
          (≋-trans (·-cong {A = W} ≋-refl eq) (·-identityʳ W))) ≋-refl) sec))
      (≋-trans (≋-sym (·-assoc D W T)) (·-cong {B = T} fac ≋-refl)) prod

open import Matrix.Determinant Z.+-*-commutativeRing using (box; product-expansion; term) renaming (D to determinant)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Data.Vec.Base using (Vec; map; tabulate; lookup; _∷_; [])
open import Data.Vec.Properties using (tabulate-∘; tabulate∘lookup)

private
  box-div : ∀ {m n} h (f : Vec (Fin m) n → ℤ) → (∀ v → h ∣ f v) → h ∣ box f
  box-div {n = zero} h f e = e []
  box-div {n = suc n} h f e = ∣-sum h (λ i → box (λ v → f (i ∷ v)))
    (λ i → box-div {n = n} h (λ v → f (i ∷ v)) (λ v → e (i ∷ v)))

  rows-div : ∀ {m r} h (L : Matrix r m) (B : Matrix m r) →
    (∀ (i : Fin r → Fin m) → h ∣ det (λ a → B (i a))) → h ∣ det (L · B)
  rows-div {m} {r} h L B e = subst (h ∣_) (sym expansion)
    (box-div h (λ v → term (tabulate L) v * determinant (map B v))
      (λ v → ∣n⇒∣m*n (term (tabulate L) v) (subst (λ w → h ∣ determinant w)
        (trans (tabulate-∘ B (lookup v)) (cong (map B) (tabulate∘lookup v))) (e (lookup v)))))
    where
    expansion : det (L · B) ≡ box (λ v → term (tabulate L) v * determinant (map B v))
    expansion = trans (cong determinant (tabulate-∘ (λ row j → sum (λ l → row l * B l j)) L))
      (product-expansion (tabulate L) B)

  cols-div : ∀ {n r} h (A : Matrix r n) (R : Matrix n r) →
    (∀ (j : Fin r → Fin n) → h ∣ det (λ a b → A a (j b))) → h ∣ det (A · R)
  cols-div h A R e = subst (h ∣_) (trans (det-cong swap) (det-transpose (A · R)))
    (rows-div h (R ᵀ) (A ᵀ) (λ j → subst (h ∣_)
      (sym (det-transpose (λ a b → A a (j b)))) (e j)))
    where
    swap : (R ᵀ) · (A ᵀ) ≋ (A · R) ᵀ
    swap i j = sum-cong-≋ (λ l → Z.*-comm (R l i) (A j l))

open import Data.Product.Base using (∃; _,_)
open import Data.Fin.Properties using (pigeonhole; <⇒≢)
open import Matrix.MinorSelection Z.+-*-commutativeRing using (rows)

-- A common divisor of all selected minors survives arbitrary integral
-- row and column combinations of the same output size.
compression-divisor : ∀ {m n k} (A : Matrix m n) h →
  (∀ (i : Fin k → Fin m) (j : Fin k → Fin n) → h ∣ det (λ a b → A (i a) (j b))) →
  (L : Matrix k m) (R : Matrix n k) → h ∣ det (L · A · R)
compression-divisor A h e L R = subst (h ∣_) (sym (det-cong (·-assoc L A R)))
  (rows-div h L (A · R) (λ i → cols-div h (λ a → A (i a)) R (e i)))

module Certificate {m n} {A : Matrix m n} (s : Result A) where
  r = pivots (Result.normal s)
  d = index (Result.normal s)
  private
    module S = Split (from-result s)
    v = right-invertible (Result.equivalent s)
    c : Core S.F d
    c = change {U = right-factor (Result.equivalent s)} {T = inverse v} (left v)
      (diagonal-core (Result.normal s))
    open Core c

  -- A compression attaining the divisor. Its rows and columns may be
  -- integral linear combinations of those of A.
  attains : det (S.P · A · V) ≡ + d
  attains = trans (det-cong (≋-trans (·-cong {B = V} reduce ≋-refl)
    (≋-trans (·-assoc D W V) (≋-trans (·-cong {A = D} ≋-refl section) (·-identityʳ D))))) product
    where
    reduce : S.P · A ≋ D · W
    reduce = ≋-trans (·-cong {A = S.P} ≋-refl (≋-sym S.factor))
      (≋-trans (≋-sym (·-assoc S.P S.J S.F))
        (≋-trans (·-cong {B = S.F} S.retract ≋-refl)
          (≋-trans (·-identityˡ S.F) (≋-sym factor))))

  compression : ∃ λ (L : Matrix r m) → ∃ λ (R : Matrix n r) → det (L · A · R) ≡ + d
  compression = S.P , V , attains

  divides : ∀ (L : Matrix r m) (R : Matrix n r) → + d ∣ det (L · A · R)
  divides L R = subst (+ d ∣_) (sym eq)
    (∣m⇒∣m*n (det (W · R)) (∣n⇒∣m*n (det (L · S.J)) ∣-refl))
    where
    expand : L · A ≋ ((L · S.J) · D) · W
    expand = ≋-trans (·-cong {A = L} ≋-refl (≋-sym S.factor))
      (≋-trans (≋-sym (·-assoc L S.J S.F))
        (≋-trans (·-cong {A = L · S.J} ≋-refl (≋-sym factor))
          (≋-sym (·-assoc (L · S.J) D W))))
    eq : det (L · A · R) ≡ det (L · S.J) * + d * det (W · R)
    eq = trans (det-cong (≋-trans (·-cong {B = R} expand ≋-refl) (·-assoc ((L · S.J) · D) W R)))
      (trans (det-mul ((L · S.J) · D) (W · R))
        (cong (_* det (W · R)) (trans (det-mul (L · S.J) D) (cong (det (L · S.J) *_) product))))

  minor : ∀ (i : Fin r → Fin m) (j : Fin r → Fin n) → + d ∣ det (λ a b → A (i a) (j b))
  minor i j = subst (+ d ∣_) (det-cong (select i A j)) (divides L R)
    where
    L = rowsAt i
    R = colsAt j

  greatest : ∀ h → (∀ (i : Fin r → Fin m) (j : Fin r → Fin n) →
    h ∣ det (λ a b → A (i a) (j b))) → h ∣ + d
  greatest h e = subst (h ∣_) attains
    (compression-divisor A h e S.P V)

  open import Data.Fin.Base using (funToFin; finToFun)
  open import Data.Fin.Properties using (any?; finToFun-funToFin)
  open import Data.Integer.Divisibility.Signed using (0∣⇒≡0) renaming (∣⇒∣ᵤ to unsigned)
  open import Data.Empty using (⊥-elim)
  open import Relation.Nullary using (yes; no; ¬_)
  open import Relation.Nullary.Decidable using (¬?)
  open import Relation.Binary.PropositionalEquality using (_≢_; cong₂)
  open import Group.ExactIndex using (positive)
  open import Arithmetic.MatrixIndex using (smith-order)
  import Data.Nat.Base as N
  import Data.Nat.Divisibility as ND

  private
    M : (Fin r → Fin m) → (Fin r → Fin n) → Matrix r r
    M i j a b = A (i a) (j b)

    test : Fin (m N.^ r) → Fin (n N.^ r) → Set
    test i j = det (M (finToFun i) (finToFun j)) ≢ + 0

    all-zero : ¬ (∃ λ i → ∃ λ j → test i j) →
      ∀ i j → + 0 ∣ det (M i j)
    all-zero none i j with det (M i j) Z.≟ + 0
    ... | yes e = subst (+ 0 ∣_) (sym e) ∣-refl
    ... | no ne = ⊥-elim (none (funToFin i , funToFin j , λ e →
      ne (trans (sym (det-cong (λ a b → cong₂ A (finToFun-funToFin i a) (finToFun-funToFin j b)))) e)))

  nonzero : ∃ λ i → ∃ λ j → det (M i j) ≢ + 0
  nonzero with any? (λ i → any? (λ j → ¬? (det (M (finToFun i) (finToFun j)) Z.≟ + 0)))
  ... | yes (i , j , ne) = finToFun i , finToFun j , ne
  ... | no none = ⊥-elim (N.≢-nonZero⁻¹ d {{positive (smith-order s)}}
    (Z.+-injective (0∣⇒≡0 (greatest (+ 0) (all-zero none)))))

  bound : ∀ i j → det (M i j) ≢ + 0 → d N.≤ Data.Integer.Base.∣ det (M i j) ∣
  bound i j ne = ND.∣⇒≤ {{N.≢-nonZero (λ e → ne (Z.∣i∣≡0⇒i≡0 e))}} (unsigned (minor i j))

  larger-zero : ∀ {k} → r N.< k → (i : Fin k → Fin m) (j : Fin k → Fin n) →
    det (λ a b → A (i a) (j b)) ≡ + 0
  larger-zero {k} lt i j = trans
    (det-cong {M = λ a b → A (i a) (j b)} {N = L · B} (λ a b → sym (S.factor (i a) (j b))))
    (0∣⇒≡0 (rows-div (+ 0) L B vanish))
    where
    L : Matrix k r
    L a t = S.J (i a) t
    B : Matrix r k
    B t b = S.F t (j b)
    vanish : ∀ (u : Fin k → Fin r) → + 0 ∣ det (λ a → B (u a))
    vanish u with det (λ a → B (u a)) Z.≟ + 0
    ... | yes eq = subst (+ 0 ∣_) (sym eq) ∣-refl
    ... | no ne with pigeonhole lt u
    ...   | a , b , ab , eq = ⊥-elim (<⇒≢ ab (rows B u ne {a} {b} eq))
