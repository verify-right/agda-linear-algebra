{-# OPTIONS --safe --without-K #-}
-- The number of matrices of a given rank over 𝔽_q: the row recursion.
--
-- A matrix is listed by its rows, appended one at a time (`toM`, with len m rows; len m = m up to `+ 1` bookkeeping).
-- N m n R counts lists of m rows in 𝔽_qⁿ whose matrix has rank R. Appending a row keeps the rank on q^rank rows and
-- raises it by one on the others (`LinearAlgebra.RankStep`), so
--   N (m+1) n (R+1) = q^(R+1) · N m n (R+1) + (qⁿ − q^R) · N m n R      (`recursion`),
-- the recursion behind E^{A,B,R}(q) = ∏_{i<R} (q^A − q^i)(q^B − q^i)/(q^R − q^i) (closed form not derived here).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _∸_; _^_)
import Data.Nat.Properties as NP
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Relation.Binary.PropositionalEquality as P
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space; Σ[_])
open import LinearAlgebra.RankStep isField inverse nontrivial using (row; inner-same; inner-up; inner-zero)
open import Counting.Finite using (indicator)
import Data.List.Base
import Probability.Finite as PF
open import Probability.FixedWeight using (total; total-+)
open import Probability.ListTotals using (total-scale)

len : ℕ → ℕ
len zero = zero
len (suc m) = len m + 1

toM : ∀ {m n} → Vec (V n) m → Matrix (len m) n
toM [] = λ ()
toM (x ∷ M) = stackM (toM M) (row (lookup x))

rank : ∀ {m n} → Vec (V n) m → ℕ
rank M = Solve.rank (toM M)

-- Lists of m rows in 𝔽_qⁿ whose matrix has rank R.
N : ∀ m n R → ℕ
N m n R = PF.Finite.sum (PF.vectors (space n) m) (λ M → indicator (does (rank M NP.≟ R)))

private
  ind : ℕ → ℕ → ℕ
  ind a b = indicator (does (a NP.≟ b))

  -- The inner count as a combination of indicators of the old rank.
  inner : ∀ {m n} (M : Vec (V n) m) R′ →
    Σ[ n ] (λ b → ind (Solve.rank (stackM (toM M) (row (lookup b)))) (suc R′))
      ≡ q ^ suc R′ * ind (rank M) (suc R′) + (q ^ n ∸ q ^ R′) * ind (rank M) R′
  inner {n = n} M R′ = go (rank M NP.≟ suc R′) (rank M NP.≟ R′)
    where
    A = toM M
    cnt = Σ[ n ] (λ b → ind (Solve.rank (stackM A (row (lookup b)))) (suc R′))
    go : (d₁ : Dec (rank M ≡ suc R′)) (d₂ : Dec (rank M ≡ R′)) →
      Σ[ n ] (λ b → ind (Solve.rank (stackM A (row (lookup b)))) (suc R′))
        ≡ q ^ suc R′ * indicator (does d₁) + (q ^ n ∸ q ^ R′) * indicator (does d₂)
    go (yes e₁) (yes e₂) = ⊥-elim (NP.1+n≢n (trans (sym e₁) e₂))
    go (yes e₁) (no _) = trans (inner-same A (suc R′) e₁) (sym (trans (cong (_+ ((q ^ n ∸ q ^ R′) * 0)) (NP.*-identityʳ (q ^ suc R′)))
                           (trans (cong (q ^ suc R′ +_) (NP.*-zeroʳ (q ^ n ∸ q ^ R′))) (NP.+-identityʳ (q ^ suc R′)))))
    go (no _) (yes e₂) = trans (sym (NP.m+n∸n≡m cnt (q ^ R′))) (trans (cong (_∸ q ^ R′) (trans (cong (λ t → cnt + q ^ t) (sym e₂)) (inner-up A (suc R′) (cong suc e₂))))
                           (sym (trans (cong (_+ (q ^ n ∸ q ^ R′) * 1) (NP.*-zeroʳ (q ^ suc R′))) (NP.*-identityʳ (q ^ n ∸ q ^ R′)))))
    go (no n₁) (no n₂) = trans (inner-zero A (suc R′) n₁ (λ e → n₂ (NP.suc-injective e)))
                           (sym (cong₂ _+_ (NP.*-zeroʳ (q ^ suc R′)) (NP.*-zeroʳ (q ^ n ∸ q ^ R′))))

-- The row recursion.
recursion : ∀ m n R′ → N (suc m) n (suc R′) ≡ q ^ suc R′ * N m n (suc R′) + (q ^ n ∸ q ^ R′) * N m n R′
recursion m n R′ =
  trans (PF.sum-cons (space n) m (λ M → indicator (does (rank M NP.≟ suc R′))))
  (trans (Probability.Finite.total-swap (λ b M → ind (Solve.rank (stackM (toM M) (row (lookup b)))) (suc R′))
            (PF.Finite.elements (space n)) (PF.Finite.elements (PF.vectors (space n) m)))
  (trans (PF.Finite.sum-cong (PF.vectors (space n) m) (λ M → inner M R′))
  (trans (total-+ (λ M → q ^ suc R′ * ind (rank M) (suc R′)) (λ M → (q ^ n ∸ q ^ R′) * ind (rank M) R′) (PF.Finite.elements (PF.vectors (space n) m)))
  (cong₂ _+_ (total-scale (q ^ suc R′) (λ M → ind (rank M) (suc R′)) (PF.Finite.elements (PF.vectors (space n) m)))
             (total-scale (q ^ n ∸ q ^ R′) (λ M → ind (rank M) R′) (PF.Finite.elements (PF.vectors (space n) m)))))))
  where import Probability.Finite

------------------------------------------------------------------------
-- Base cases.

open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank≤columns; rank-transpose; _ᵀ)

private
  rank≤rows : ∀ {k n} (A : Matrix k n) → Solve.rank A ℕ.≤ k
  rank≤rows A = NP.≤-trans (NP.≤-reflexive (sym (rank-transpose A))) (rank≤columns (A ᵀ))

  rank-bound : ∀ {m n} (M : Vec (V n) m) → rank M ℕ.≤ n
  rank-bound M = rank≤columns (toM M)

-- No rows: rank 0.
N-empty : ∀ n R → N 0 n R ≡ ind 0 R
N-empty n R = trans (NP.+-identityʳ _) (cong (λ r → indicator (does (r NP.≟ R))) (NP.n≤0⇒n≡0 (rank≤rows (toM {0} {n} []))))

-- Ranks above n do not occur.
N-big : ∀ m n R → n ℕ.< R → N m n R ≡ 0
N-big m n R lt = trans (PF.Finite.sum-cong (PF.vectors (space n) m) zero-at) (total-zero (PF.Finite.elements (PF.vectors (space n) m)))
  where
  zero-at : ∀ M → indicator (does (rank M NP.≟ R)) ≡ 0
  zero-at M = go (rank M NP.≟ R)
    where
    go : (d : Dec (rank M ≡ R)) → indicator (does d) ≡ 0
    go (no _) = refl
    go (yes e) = ⊥-elim (NP.<⇒≱ lt (NP.≤-trans (NP.≤-reflexive (sym e)) (rank-bound M)))
  total-zero : ∀ {X : Set} (xs : Data.List.Base.List X) → total (λ _ → 0) xs ≡ 0
  total-zero Data.List.Base.[] = refl
  total-zero (x Data.List.Base.∷ xs) = total-zero xs

-- Rank zero: appending a row keeps rank 0 only for the zero row.
N-zero : ∀ m n → N (suc m) n 0 ≡ N m n 0
N-zero m n =
  trans (PF.sum-cons (space n) m (λ M → indicator (does (rank M NP.≟ 0))))
  (trans (Probability.Finite.total-swap (λ b M → ind (Solve.rank (stackM (toM M) (row (lookup b)))) 0)
            (PF.Finite.elements (space n)) (PF.Finite.elements (PF.vectors (space n) m)))
  (PF.Finite.sum-cong (PF.vectors (space n) m) inner0))
  where
  import Probability.Finite
  inner0 : ∀ M → Σ[ n ] (λ b → ind (Solve.rank (stackM (toM M) (row (lookup b)))) 0) ≡ ind (rank M) 0
  inner0 M = go (rank M NP.≟ 0)
    where
    go : (d : Dec (rank M ≡ 0)) → Σ[ n ] (λ b → ind (Solve.rank (stackM (toM M) (row (lookup b)))) 0) ≡ indicator (does d)
    go (yes e) = inner-same (toM M) 0 e
    go (no ne) = inner-zero (toM M) 0 ne (λ ())
