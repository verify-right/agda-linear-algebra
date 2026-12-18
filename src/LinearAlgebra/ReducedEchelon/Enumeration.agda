{-# OPTIONS --safe --without-K #-}
-- An enumeration of the reduced echelon shapes `Shape.RREF`, each element listed exactly once.
--
-- Over a finite type A (given as `Probability.Finite.Finite`), `all n k` lists the n-column, k-row shapes: those starting
-- with a pivot column (from `all (n−1) (k−1)`), and those starting with a free column v ∈ Aᵏ (from `all (n−1) k`). Shape
-- equality is decidable (`_≟R_`), `once-all` says every shape occurs exactly once, and so `length (all n k)` is the number
-- of shapes (`length-all`), which is the recursion of the Gaussian binomial (`LinearAlgebra.GaussianBinomial.rref-count`).
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
import Probability.Finite as PF
import Relation.Binary.PropositionalEquality as P
module LinearAlgebra.ReducedEchelon.Enumeration (A : Set) (FA : PF.Finite (P.setoid A)) where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Product using (_×-dec_)
open import Relation.Nullary.Decidable using (map′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.Definitions using (DecidableEquality)
import Data.Nat.Properties as NP
open import LinearAlgebra.ReducedEchelon.Shape A using (RREF; pivot; free) renaming ([] to nil)
open import Probability.FixedWeight using (count; count-++; count-map; count-cong; count-none; count-total; total)
open import Probability.Finite using (total-concatMap; total-one)

Vs : ∀ k → PF.Finite (P.setoid (Vec A k))
Vs k = PF.vectors≡ FA k

_≟V_ : ∀ {k} → DecidableEquality (Vec A k)
_≟V_ {k} = PF.Finite._≟_ (Vs k)

private
  pivot-inj : ∀ {n k} {E F : RREF n k} → pivot E ≡ pivot F → E ≡ F
  pivot-inj refl = refl

  free-inj : ∀ {n k} {v w : Vec A k} {E F : RREF n k} → free v E ≡ free w F → v ≡ w × E ≡ F
  free-inj refl = refl , refl

infix 4 _≟R_
_≟R_ : ∀ {n k} → DecidableEquality (RREF n k)
nil ≟R nil = yes refl
pivot E ≟R pivot F = map′ (cong pivot) pivot-inj (E ≟R F)
pivot E ≟R free w F = no (λ ())
free v E ≟R pivot F = no (λ ())
free v E ≟R free w F = map′ (λ { (refl , refl) → refl }) free-inj (v ≟V w ×-dec E ≟R F)

all : ∀ n k → List (RREF n k)
pivots : ∀ n k → List (RREF (suc n) k)
pivots n zero = []
pivots n (suc k) = map pivot (all n k)
frees : ∀ n k → List (RREF (suc n) k)
frees n k = concatMap (λ v → map (free v) (all n k)) (PF.Finite.elements (Vs k))
all zero zero = nil ∷ []
all zero (suc k) = []
all (suc n) k = pivots n k ++ frees n k

private
  count-and : ∀ {B : Set} b (q : B → Bool) L → count (λ y → b ∧ q y) L ≡ (if b then count q L else 0)
  count-and true q L = refl
  count-and false q L = count-none (λ y → false ∧ q y) (λ _ → refl) L

  -- count over a concatMap = total of the counts.
  count-concatMap : ∀ {X Y : Set} (p : Y → Bool) (f : X → List Y) xs → count p (concatMap f xs) ≡ total (λ x → count p (f x)) xs
  count-concatMap p f xs = trans (count-total p (concatMap f xs))
    (trans (total-concatMap (λ y → if p y then 1 else 0) f xs) (total-cong′ xs))
    where
    total-cong′ : ∀ ys → total (λ x → total (λ y → if p y then 1 else 0) (f x)) ys ≡ total (λ x → count p (f x)) ys
    total-cong′ [] = refl
    total-cong′ (y ∷ ys) = cong₂ _+_ (sym (count-total p (f y))) (total-cong′ ys)

  total-zero : ∀ {X : Set} (xs : List X) → total (λ _ → 0) xs ≡ 0
  total-zero [] = refl
  total-zero (x ∷ xs) = total-zero xs

  total-cong″ : ∀ {X : Set} {g h : X → ℕ} → (∀ x → g x ≡ h x) → ∀ xs → total g xs ≡ total h xs
  total-cong″ e [] = refl
  total-cong″ e (x ∷ xs) = cong₂ _+_ (e x) (total-cong″ e xs)

once-all : ∀ n k (x : RREF n k) → count (λ y → does (x ≟R y)) (all n k) ≡ 1
once-all zero zero nil = refl
once-all zero (suc k) ()
once-all (suc n) k x = trans (count-++ (λ y → does (x ≟R y)) (pivots n k) (frees n k)) (split x)
  where
  ih = once-all n

  pivot-in-pivots : ∀ {k} (E : RREF n k) → count (λ y → does (pivot E ≟R y)) (pivots n (suc k)) ≡ 1
  pivot-in-pivots {k} E = trans (count-map (λ y → does (pivot E ≟R y)) pivot (all n k)) (ih k E)

  pivot-in-frees : ∀ {k} (E : RREF n k) → count (λ y → does (pivot E ≟R y)) (frees n (suc k)) ≡ 0
  pivot-in-frees {k} E = trans (count-concatMap (λ y → does (pivot E ≟R y)) (λ v → map (free v) (all n (suc k))) (PF.Finite.elements (Vs (suc k))))
    (trans (total-cong″ (λ w → trans (count-map (λ y → does (pivot E ≟R y)) (free w) (all n (suc k)))
      (count-none (λ y → does (pivot E ≟R free w y)) (λ _ → refl) (all n (suc k)))) (PF.Finite.elements (Vs (suc k))))
      (total-zero (PF.Finite.elements (Vs (suc k)))))

  free-in-pivots : ∀ {k} (v : Vec A k) (E : RREF n k) → count (λ y → does (free v E ≟R y)) (pivots n k) ≡ 0
  free-in-pivots {zero} v E = refl
  free-in-pivots {suc k} v E = trans (count-map (λ y → does (free v E ≟R y)) pivot (all n k)) (count-none (λ y → does (free v E ≟R pivot y)) (λ _ → refl) (all n k))

  free-in-frees : ∀ {k} (v : Vec A k) (E : RREF n k) → count (λ y → does (free v E ≟R y)) (frees n k) ≡ 1
  free-in-frees {k} v E = trans (count-concatMap (λ y → does (free v E ≟R y)) (λ w → map (free w) (all n k)) (PF.Finite.elements (Vs k)))
    (trans (total-cong″ per (PF.Finite.elements (Vs k)))
      (trans (sym (count-total (λ w → does (v ≟V w)) (PF.Finite.elements (Vs k)))) (PF.Finite.once (Vs k) v)))
    where
    per : ∀ w → count (λ y → does (free v E ≟R y)) (map (free w) (all n k)) ≡ (if does (v ≟V w) then 1 else 0)
    per w = trans (count-map (λ y → does (free v E ≟R y)) (free w) (all n k))
      (trans (count-and (does (v ≟V w)) (λ y → does (E ≟R y)) (all n k)) (cong (λ c → if does (v ≟V w) then c else 0) (ih k E)))

  split : ∀ {k} (x : RREF (suc n) k) → count (λ y → does (x ≟R y)) (pivots n k) + count (λ y → does (x ≟R y)) (frees n k) ≡ 1
  split {zero} (free v E) = cong₂ _+_ (free-in-pivots v E) (free-in-frees v E)
  split {suc k} (pivot E) = cong₂ _+_ (pivot-in-pivots E) (pivot-in-frees E)
  split {suc k} (free v E) = cong₂ _+_ (free-in-pivots v E) (free-in-frees v E)

-- length of the list = number of shapes: the recursion of the Gaussian binomial.
length-++ : ∀ {X : Set} (xs ys : List X) → length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

private
  length-map : ∀ {X Y : Set} (f : X → Y) xs → length (map f xs) ≡ length xs
  length-map f [] = refl
  length-map f (x ∷ xs) = cong suc (length-map f xs)

  length-concatMap : ∀ {X Y : Set} (f : X → List Y) (c : ℕ) xs → (∀ x → length (f x) ≡ c) → length (concatMap f xs) ≡ length xs * c
  length-concatMap f c [] h = refl
  length-concatMap f c (x ∷ xs) h = trans (length-++ (f x) (concatMap f xs)) (cong₂ _+_ (h x) (length-concatMap f c xs h))

-- The number of shapes: Gaussian-binomial recursion with s = |A|.
shape-count : ℕ → ℕ → ℕ
shape-count zero zero = 1
shape-count zero (suc k) = 0
shape-count (suc n) zero = PF.Finite.size FA ^ 0 * shape-count n 0
shape-count (suc n) (suc k) = shape-count n k + PF.Finite.size FA ^ suc k * shape-count n (suc k)

length-all : ∀ n k → length (all n k) ≡ shape-count n k
length-all zero zero = refl
length-all zero (suc k) = refl
length-all (suc n) zero = trans (length-++ [] (frees n 0)) (trans (length-concatMap (λ v → map (free v) (all n 0)) (shape-count n 0) (PF.Finite.elements (Vs 0)) (λ v → trans (length-map (free v) (all n 0)) (length-all n 0)))
  (cong (_* shape-count n 0) (trans (sym (size-eq 0)) (PF.vectors-size FA 0))))
  where
  size-eq : ∀ k → PF.Finite.size (Vs k) ≡ length (PF.Finite.elements (Vs k))
  size-eq k = refl
length-all (suc n) (suc k) = trans (length-++ (pivots n (suc k)) (frees n (suc k)))
  (cong₂ _+_ (trans (length-map pivot (all n k)) (length-all n k))
    (trans (length-concatMap (λ v → map (free v) (all n (suc k))) (shape-count n (suc k)) (PF.Finite.elements (Vs (suc k)))
              (λ v → trans (length-map (free v) (all n (suc k))) (length-all n (suc k))))
      (cong (_* shape-count n (suc k)) (PF.vectors-size FA (suc k)))))
