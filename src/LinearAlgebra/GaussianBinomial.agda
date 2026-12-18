{-# OPTIONS --safe --without-K #-}
-- Counting reduced echelon matrices: the Gaussian-binomial recursion and #Gr(r, n) · |GL_r| = ∏_{i<r}(qⁿ − qⁱ).
--
-- `ReducedEchelon.Shape.RREF n k` (n columns, k rows) is built by prepending columns: `pivot E : RREF (n+1) (k+1)` from
-- E : RREF n k, or `free v E : RREF (n+1) k` with v ∈ 𝔽_qᵏ and E : RREF n k. Its number of elements therefore satisfies
--   rref-count (n+1) (k+1) = rref-count n k + q^{k+1} · rref-count n (k+1),   rref-count (n+1) 0 = rref-count n 0,
-- the recursion of the Gaussian binomial [n, k]_q. Reduced echelon matrices are the canonical presentations of the
-- k-dimensional subspaces of 𝔽_qⁿ (`ReducedEchelon.Existence.canonical`, `ReducedEchelon.unique`), so rref-count n k is
-- #Gr(k, n). `grassmann-count` proves  rref-count n r · ∏_{i<r}(qʳ − qⁱ) = ∏_{i<r}(qⁿ − qⁱ)  over ℤ: the full-row-rank
-- r × n matrices are the ordered bases of the r-dimensional subspaces (`RankCountFull.full-row`). The recursion is
-- the structural count of the constructors; that `rref-count` is the cardinality of the type is `rref-cardinality`: the enumeration of
-- `ReducedEchelon.Enumeration` lists every shape exactly once (`once-all`) and has length `rref-count`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.GaussianBinomial {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _^_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.RankCountClosed isField inverse nontrivial using (F; qz; pos-^; F-shift; F-vanish)

rref-count : ℕ → ℕ → ℕ
rref-count zero zero = 1
rref-count zero (suc k) = 0
rref-count (suc n) zero = rref-count n 0
rref-count (suc n) (suc k) = rref-count n k ℕ.+ q ℕ.^ suc k ℕ.* rref-count n (suc k)

grassmann-count : ∀ n r → + (rref-count n r) * F r r ≡ F n r
grassmann-count zero zero = refl
grassmann-count zero (suc k) = trans (ZP.*-zeroˡ (F (suc k) (suc k))) (sym (F-vanish zero k ℕ.z≤n))
grassmann-count (suc n) zero = grassmann-count n zero
grassmann-count (suc n) (suc k) = trans (cong (_* F (suc k) (suc k)) cast) (trans (cong (λ D → (c1 + Q * c2) * D) (F-shift k k))
  (trans (step c1 c2 a Q y) (trans (cong₂ (λ u v → u * ((Q - + 1) * y) + Q * v) ih1 ih2′) fin)))
  where
  c1 = + (rref-count n k)
  c2 = + (rref-count n (suc k))
  a = F k k
  y = qz ^ k
  x = qz ^ n
  Q = qz ^ suc k

  cast : + (rref-count n k ℕ.+ q ℕ.^ suc k ℕ.* rref-count n (suc k)) ≡ c1 + Q * c2
  cast = trans (ZP.pos-+ (rref-count n k) (q ℕ.^ suc k ℕ.* rref-count n (suc k)))
    (cong (λ t → c1 + t) (trans (ZP.pos-* (q ℕ.^ suc k) (rref-count n (suc k))) (cong (λ t → t * c2) (pos-^ (suc k)))))

  ih1 : c1 * a ≡ F n k
  ih1 = grassmann-count n k
  ih2 : c2 * F (suc k) (suc k) ≡ F n (suc k)
  ih2 = grassmann-count n (suc k)
  ih2′ : c2 * ((Q - + 1) * y * a) ≡ F n k * (x - y)
  ih2′ = trans (cong (c2 *_) (sym (F-shift k k))) ih2

  -- (c1 + Q c2) · D = (c1 a)((Q − 1) y) + Q (c2 D) for D = (Q − 1) y a.
  step : ∀ c1 c2 a Q y → (c1 + Q * c2) * ((Q - + 1) * y * a) ≡ (c1 * a) * ((Q - + 1) * y) + Q * (c2 * ((Q - + 1) * y * a))
  step = solve-∀

  -- F n k ((Q−1) y) + Q F n k (x − y) = (qz x − 1) y F n k, with Q = qz y.
  fin : F n k * ((Q - + 1) * y) + Q * (F n k * (x - y)) ≡ F (suc n) (suc k)
  fin = trans (finRing qz y x (F n k) Q-def) (sym (F-shift n k))
    where
    Q-def : Q ≡ qz * y
    Q-def = refl
    finRing : ∀ c y x f → Q ≡ c * y → f * ((Q - + 1) * y) + Q * (f * (x - y)) ≡ (c * x - + 1) * y * f
    finRing c y x f e = trans (cong (λ t → f * ((t - + 1) * y) + t * (f * (x - y))) e) (finRing′ c y x f)
      where
      finRing′ : ∀ c y x f → f * ((c * y - + 1) * y) + (c * y) * (f * (x - y)) ≡ (c * x - + 1) * y * f
      finRing′ = solve-∀

-- `rref-count` is the number of shapes: the enumeration of `ReducedEchelon.Enumeration` over Fin q lists each shape once
-- (`Enumeration.once-all`) and has this length.
import Probability.Finite as PF
open import LinearAlgebra.ReducedEchelon.Enumeration (Fin q) (PF.fin q) using (all; once-all; length-all; shape-count)
open import Data.List.Base using (length)

private
  length-map′ : ∀ {X Y : Set} (f : X → Y) (xs : Data.List.Base.List X) → length (Data.List.Base.map f xs) ≡ length xs
  length-map′ f Data.List.Base.[] = refl
  length-map′ f (x Data.List.Base.∷ xs) = cong suc (length-map′ f xs)
  import Data.List.Base

  fin-size : ∀ k → PF.Finite.size (PF.fin k) ≡ k
  fin-size zero = refl
  fin-size (suc k) = cong suc (trans (length-map′ Data.Fin.Base.suc (PF.Finite.elements (PF.fin k))) (fin-size k))
    where import Data.Fin.Base

  shape≡rref : ∀ n k → shape-count n k ≡ rref-count n k
  shape≡rref zero zero = refl
  shape≡rref zero (suc k) = refl
  shape≡rref (suc n) zero = trans (NP.+-identityʳ _) (shape≡rref n 0)
  shape≡rref (suc n) (suc k) = cong₂ ℕ._+_ (shape≡rref n k) (cong₂ ℕ._*_ (cong (ℕ._^ suc k) (fin-size q)) (shape≡rref n (suc k)))

rref-cardinality : ∀ n k → length (all n k) ≡ rref-count n k
rref-cardinality n k = trans (length-all n k) (shape≡rref n k)
