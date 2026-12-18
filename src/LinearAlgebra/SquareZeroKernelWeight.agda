{-# OPTIONS --safe --without-K #-}
-- The random-kernel bound with Bd = the nonzero vectors of Hamming weight ≤ t (atg_11 §6).
--
-- With M = m + 1, C(M, w) (q−1)^w vectors of weight w (`WeightCount.weight-count`), the ball Bd of weight 1 … t has
-- Σ_{w=1}^t C(M,w)(q−1)^w elements (`ball-length`), and `SquareZeroKernelBound.random-kernel-bound` gives
--   #bad · (q^M − 1) ≤ (Σ_{w=1}^t C(M,w)(q−1)^w) · (q^{M−L} − 1) · #S                      (`random-kernel-bound-weight`).
-- For q = 2 the weights are the binomial coefficients of the report.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroKernelWeight {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (filterᵇ; length)
import Data.List.Base
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (does; yes; no; Dec)
open import Relation.Nullary.Decidable using (T?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space)
open import LinearAlgebra.WeightCount isField inverse nontrivial using (wt; C; weight-count)
open import LinearAlgebra.NonzeroVectors isField inverse nontrivial using (Vs; Z)
open import LinearAlgebra.SquareZeroKernelBound isField inverse nontrivial using (Nz; random-kernel-bound; badCount; kappa; sizeS)
open import Counting.Finite using (vectors; count; indicator)
open import Counting.FiniteBridge using (count-agrees)
open import Probability.FixedWeight using (total; choose)
open import Probability.Finite using (total-one)
open import Probability.ListTotals using (total-filterᵇ)
import Probability.Finite as PF
open CommutativeRing Field using (0#)

leb : ℕ → ℕ → Bool
leb zero _ = true
leb (suc k) zero = false
leb (suc k) (suc t) = leb k t

-- The weight ball {v : 1 ≤ wt v ≤ t}.
ball : ℕ → ∀ {n} → Vec (Fin q) n → Bool
ball t v = leb 1 (wt v) ∧ leb (wt v) t

private
  ind : Bool → ℕ
  ind b = if b then 1 else 0

  -- [k ≤ t+1] = [k ≤ t] + [k = t+1].
  step-≤ : ∀ k t → ind (leb k (suc t)) ≡ ind (leb k t) + indicator (does (k NP.≟ suc t))
  step-≤ zero t = refl
  step-≤ (suc k) zero with k
  ... | zero = refl
  ... | suc k′ = refl
  step-≤ (suc k) (suc t) = trans (step-≤ k t) (cong (ind (leb k t) +_) refl)

  step-ball : ∀ t k → ind (leb 1 k ∧ leb k (suc t)) ≡ ind (leb 1 k ∧ leb k t) + indicator (does (k NP.≟ suc t))
  step-ball t zero = refl
  step-ball t (suc k) = step-≤ (suc k) t

  ind-T : ∀ b → indicator (does (T? b)) ≡ ind b
  ind-T true = refl
  ind-T false = refl

  B : ℕ → ℕ → ℕ
  B M t = count (vectors q M) (λ v → T? (ball t v))

  B-zero : ∀ M → B M 0 ≡ 0
  B-zero M = trans (sum-cong-≋ {x = λ i → indicator (does (T? (ball 0 (Counting.Finite.to (vectors q M) i))))} {y = λ _ → 0} (λ i → trans (ind-T (ball 0 (Counting.Finite.to (vectors q M) i))) (zero-ball (Counting.Finite.to (vectors q M) i))))
    (trans (sum-const (Counting.Finite.size (vectors q M))) (NP.*-zeroʳ (Counting.Finite.size (vectors q M))))
    where
    zero-ball : ∀ {n} (v : Vec (Fin q) n) → ind (ball 0 v) ≡ 0
    zero-ball v with wt v
    ... | zero = refl
    ... | suc _ = refl
    sum-const : ∀ n → sum {n} (λ _ → 0) ≡ n * 0
    sum-const zero = refl
    sum-const (suc n) = sum-const n

  B-step : ∀ M t → B M (suc t) ≡ B M t + C M (suc t)
  B-step M t = trans (sum-cong-≋ {x = λ i → indicator (does (T? (ball (suc t) (Counting.Finite.to (vectors q M) i))))}
      {y = λ i → ind (ball t (Counting.Finite.to (vectors q M) i)) + indicator (does (wt (Counting.Finite.to (vectors q M) i) NP.≟ suc t))}
      (λ i → trans (ind-T (ball (suc t) (Counting.Finite.to (vectors q M) i))) (step-ball t (wt (Counting.Finite.to (vectors q M) i)))))
    (trans (∑-distrib-+ {n = Counting.Finite.size (vectors q M)} (λ i → ind (ball t (Counting.Finite.to (vectors q M) i))) (λ i → indicator (does (wt (Counting.Finite.to (vectors q M) i) NP.≟ suc t))))
      (cong (_+ C M (suc t)) (sum-cong-≋ {x = λ i → ind (ball t (Counting.Finite.to (vectors q M) i))} {y = λ i → indicator (does (T? (ball t (Counting.Finite.to (vectors q M) i))))} (λ i → sym (ind-T (ball t (Counting.Finite.to (vectors q M) i)))))))

-- Σ_{w=1}^t C(M, w)(q−1)^w.
ballSum : ℕ → ℕ → ℕ
ballSum M zero = 0
ballSum M (suc t) = ballSum M t + choose M (suc t) * (q ∸ 1) ^ suc t

private
  B≡ballSum : ∀ M t → B M t ≡ ballSum M t
  B≡ballSum M zero = B-zero M
  B≡ballSum M (suc t) = trans (B-step M t) (cong₂ _+_ (B≡ballSum M t) (weight-count M (suc t)))

  -- length of a filter of the enumeration = count.
  length-filter : ∀ M (p : Vec (Fin q) M → Bool) → length (filterᵇ p (Vs M)) ≡ count (vectors q M) (λ v → T? (p v))
  length-filter M p = trans (sym (total-one (filterᵇ p (Vs M))))
    (trans (total-filterᵇ p (λ _ → 1) (Vs M))
      (trans (total-cong′ (Vs M)) (sym (count-agrees (vectors q M) (λ x y → PF.Finite._≟_ (space M) x y) (λ v → T? (p v))))))
    where
    total-cong′ : ∀ xs → total (λ x → if p x then 1 else 0) xs ≡ total (λ x → indicator (does (T? (p x)))) xs
    total-cong′ Data.List.Base.[] = refl
    total-cong′ (x Data.List.Base.∷ xs) = cong₂ _+_ (sym (ind-T (p x))) (total-cong′ xs)

ball-length : ∀ m t → length (filterᵇ (ball t) (Vs (suc m))) ≡ ballSum (suc m) t
ball-length m t = trans (length-filter (suc m) (ball t)) (B≡ballSum (suc m) t)

private
  and-left : ∀ a b → (a ∧ b) ≡ true → a ≡ true
  and-left true b e = refl

  nz-wt : ∀ {n} (v : Vec (Fin q) n) → leb 1 (wt v) ≡ true → Nz v
  nz-wt [] ()
  nz-wt (x ∷ v) h = go (x ≟ 𝟘) h
    where
    go : (d : Dec (x ≡ 𝟘)) → leb 1 ((if does d then 0 else 1) + wt v) ≡ true → Nz (x ∷ v)
    go (no ne) _ = Fin.zero , ne
    go (yes _) h′ with nz-wt v h′
    ... | i , ne = Fin.suc i , ne

ball-nz : ∀ t {n} (v : Vec (Fin q) n) → ball t v ≡ true → Nz v
ball-nz t v h = nz-wt v (and-left _ _ h)

-- Pr[X has a nonzero kernel vector of weight ≤ t] ≤ Σ_{w=1}^t C(M,w)(q−1)^w · (q^{M−L} − 1) / (q^M − 1).
random-kernel-bound-weight : ∀ m L t →
  badCount m L (ball t) * length (Z (suc m)) ≤ ballSum (suc m) t * (kappa m L * sizeS m L)
random-kernel-bound-weight m L t = NP.≤-trans (random-kernel-bound m L (ball t) (ball-nz t))
  (NP.≤-reflexive (cong (_* (kappa m L * sizeS m L)) (ball-length m t)))
