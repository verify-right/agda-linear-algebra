{-# OPTIONS --safe --without-K #-}
-- The number of vectors of Hamming weight w in 𝔽_qⁿ is C(n, w)·(q−1)^w.
--
-- wt counts the coordinates different from 0. With C n w the number of such vectors of length n, splitting the first
-- coordinate into 0 and the q−1 nonzero values gives C (n+1) w = C n w + (q−1)·C n (w−1) (`weight-recursion`), whence
-- C n w = choose n w · (q−1)^w (`weight-count`). For q = 2 these are the binomial coefficients in the random-kernel
-- bound of atg_11 §6.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.WeightCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Counting.Finite using (vectors; count; count-cons; indicator)
open import Relation.Unary using (Pred; Decidable)
import Counting.Finite

-- Σ f = f x₀ + Σ_{x ≠ x₀} f x.
sum-at : ∀ n (f : Fin n → ℕ) (x₀ : Fin n) → sum {n} f ≡ f x₀ + sum {n} (λ x → if does (x ≟ x₀) then 0 else f x)
sum-at (suc n) f Fin.zero = cong (f Fin.zero +_) (sum-cong-≋ {n} (λ x → refl))
sum-at (suc n) f (Fin.suc y) = trans (cong (f Fin.zero +_) (sum-at n (λ x → f (Fin.suc x)) y)) (swap3 (f Fin.zero) (f (Fin.suc y)) (sum {n} (λ x → if does (x ≟ y) then 0 else f (Fin.suc x))))
  where
  swap3 : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap3 = solve-∀

-- Hamming weight: the number of nonzero coordinates.
wt : ∀ {n} → Vec (Fin q) n → ℕ
wt [] = 0
wt (x ∷ v) = (if does (x ≟ 𝟘) then 0 else 1) + wt v

C : ℕ → ℕ → ℕ
C n w = count (vectors q n) (λ v → wt v NP.≟ w)

private
  open import Relation.Nullary.Decidable using (dec-true; dec-false)
  open import Data.Product.Base using (_,_)
  open import Counting.Finite using (does-⇔)

  count-≡ : ∀ n {a b} {P : Pred (Vec (Fin q) n) a} {Q : Pred (Vec (Fin q) n) b} (P? : Decidable P) (Q? : Decidable Q) →
    (∀ v → does (P? v) ≡ does (Q? v)) → count (vectors q n) P? ≡ count (vectors q n) Q?
  count-≡ n P? Q? e = sum-cong-≋ (λ i → cong indicator (e (Counting.Finite.to (vectors q n) i)))

  sum-const : ∀ n c → sum {n} (λ _ → c) ≡ n * c
  sum-const zero c = refl
  sum-const (suc n) c = cong (c +_) (sum-const n c)

  wt-zero : ∀ {n} (u : Vec (Fin q) n) → wt (𝟘 ∷ u) ≡ wt u
  wt-zero u = cong (λ b → (if b then 0 else 1) + wt u) (dec-true (𝟘 ≟ 𝟘) refl)

  wt-nonzero : ∀ {n} x (u : Vec (Fin q) n) → x ≢ 𝟘 → wt (x ∷ u) ≡ suc (wt u)
  wt-nonzero x u ne = cong (λ b → (if b then 0 else 1) + wt u) (dec-false (x ≟ 𝟘) ne)

  nz-fin : ∀ {k} → Fin k → ∃ λ k′ → k ≡ suc k′
  nz-fin {suc k} _ = k , refl

-- Splitting off the first coordinate.
c1 : ℕ → ℕ → ℕ
c1 n w = count (vectors q n) (λ u → suc (wt u) NP.≟ w)

weight-recursion : ∀ n w → C (suc n) w ≡ C n w + (q ∸ 1) * c1 n w
weight-recursion n w = trans (count-cons q n (λ v → wt v NP.≟ w))
  (trans (sum-at q g 𝟘) (cong₂ _+_ g0 rest))
  where
  g : Fin q → ℕ
  g x = count (vectors q n) (λ u → wt (x ∷ u) NP.≟ w)

  g0 : g 𝟘 ≡ C n w
  g0 = count-≡ n (λ u → wt (𝟘 ∷ u) NP.≟ w) (λ u → wt u NP.≟ w) (λ u → cong (λ k → does (k NP.≟ w)) (wt-zero u))

  gx : ∀ x → x ≢ 𝟘 → g x ≡ c1 n w
  gx x ne = count-≡ n (λ u → wt (x ∷ u) NP.≟ w) (λ u → suc (wt u) NP.≟ w) (λ u → cong (λ k → does (k NP.≟ w)) (wt-nonzero x u ne))

  pw : ∀ x (d : Dec (x ≡ 𝟘)) → (if does d then 0 else g x) ≡ (if does d then 0 else c1 n w)
  pw x (yes _) = refl
  pw x (no ne) = gx x ne

  pointwise : ∀ x → (if does (x ≟ 𝟘) then 0 else g x) ≡ (if does (x ≟ 𝟘) then 0 else c1 n w)
  pointwise x = pw x (x ≟ 𝟘)

  rest : sum {q} (λ x → if does (x ≟ 𝟘) then 0 else g x) ≡ (q ∸ 1) * c1 n w
  rest with nz-fin 𝟘
  ... | q′ , e = trans (sum-cong-≋ pointwise) (NP.+-cancelˡ-≡ (c1 n w) _ _ (trans (sym (sum-at q (λ _ → c1 n w) 𝟘))
    (trans (sum-const q (c1 n w)) qdecomp)))
    where
    qdecomp : q * c1 n w ≡ c1 n w + (q ∸ 1) * c1 n w
    qdecomp = trans (cong (_* c1 n w) e) (cong (c1 n w +_) (sym (cong (λ k → (k ∸ 1) * c1 n w) e)))

private
  c1-zero : ∀ n → c1 n 0 ≡ 0
  c1-zero n = trans (sum-cong-≋ {x = λ i → indicator (does (suc (wt (Counting.Finite.to (vectors q n) i)) NP.≟ 0))} {y = λ _ → 0} (λ i → refl))
    (trans (sum-const (Counting.Finite.size (vectors q n)) 0) (NP.*-zeroʳ (Counting.Finite.size (vectors q n))))

  c1-suc : ∀ n w → c1 n (suc w) ≡ C n w
  c1-suc n w = count-≡ n (λ u → suc (wt u) NP.≟ suc w) (λ u → wt u NP.≟ w) (λ u → refl)

open import Probability.FixedWeight using (choose)

-- C n w = C(n, w) (q−1)^w.
weight-count : ∀ n w → C n w ≡ choose n w * (q ∸ 1) ^ w
weight-count zero zero = refl
weight-count zero (suc w) = refl
weight-count (suc n) zero = trans (weight-recursion n 0)
  (trans (cong₂ _+_ (weight-count n 0) (cong ((q ∸ 1) *_) (c1-zero n))) (trans (cong (1 +_) (NP.*-zeroʳ (q ∸ 1))) (NP.+-identityʳ 1)))
weight-count (suc n) (suc w) = trans (weight-recursion n (suc w))
  (trans (cong₂ _+_ (weight-count n (suc w)) (cong ((q ∸ 1) *_) (trans (c1-suc n w) (weight-count n w))))
    (ring (choose n w) (choose n (suc w)) (q ∸ 1) ((q ∸ 1) ^ w)))
  where
  ring : ∀ a b r p → b * (r * p) + r * (a * p) ≡ (a + b) * (r * p)
  ring = solve-∀
