{-# OPTIONS --safe --without-K #-}
-- Matrices with rows in a kernel: counted by their kernel coordinates.
--
-- For H : a × n of nullity ν, the number of lists of m rows of 𝔽_qⁿ that all lie in ker H and have rank R is the number
-- of lists of m rows of 𝔽_q^ν of rank R, N m ν R (`kernel-rows-count`). The injection Y ↦ K·Y (`KernelCoordinates.lift`)
-- has the decidable image {rows in ker H}, so `Counting.InjectionSum.injection-sum` applies; rank is preserved by `lift-rank`.
-- With `RankCountFull.full-row` this counts, e.g., the full-row-rank matrices with rows in a kernel: F(ν, m).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KernelRowCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space)
open import LinearAlgebra.KernelCount isField inverse using (kernel?)
open import LinearAlgebra.GeneralLinear isField inverse nontrivial using (matR; rank-toM)
open import LinearAlgebra.RankCount isField inverse nontrivial using (N)
import LinearAlgebra.RankCount isField inverse nontrivial as RC
import LinearAlgebra.KernelCoordinates isField inverse nontrivial as KC
import LinearAlgebra.KernelBasis isField inverse nontrivial as KB
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import Counting.Finite using (indicator)
import Counting.InjectionSum
import Probability.Finite as PF
open import Probability.FixedWeight using (total; count)
import Probability.FixedWeight

private
  vec-ext : ∀ {k} {A : Set} {x y : Vec A k} → (∀ i → lookup x i ≡ lookup y i) → x ≡ y
  vec-ext {x = x} {y} e = trans (sym (tabulate∘lookup x)) (trans (tabulate-cong e) (tabulate∘lookup y))

module _ {a n} (H : Matrix a n) (m : ℕ) where
  private
    ν = Solve.nullity H
    FA = PF.vectors≡ (space n) m
    FB = PF.vectors≡ (space ν) m

  liftV : Vec (V ν) m → Vec (V n) m
  liftV Y = tabulate (λ i → tabulate (λ j → KC.lift H (matR Y) i j))

  coordsV : Vec (V n) m → Vec (V ν) m
  coordsV Z = tabulate (λ i → tabulate (λ k → KC.coords H (matR Z) i k))

  private
    matR-lift : ∀ Y → matR (liftV Y) ≈ KC.lift H (matR Y)
    matR-lift Y i j = trans (cong (λ r → lookup r j) (lookup∘tabulate (λ i → tabulate (λ j → KC.lift H (matR Y) i j)) i)) (lookup∘tabulate (λ j → KC.lift H (matR Y) i j) j)

    matR-coords : ∀ Z → matR (coordsV Z) ≈ KC.coords H (matR Z)
    matR-coords Z i k = trans (cong (λ r → lookup r k) (lookup∘tabulate (λ i → tabulate (λ k → KC.coords H (matR Z) i k)) i)) (lookup∘tabulate (λ k → KC.coords H (matR Z) i k) k)

    row-ext : ∀ {k} {X Y : Matrix m k} → X ≈ Y → ∀ i → tabulate (X i) ≡ tabulate (Y i)
    row-ext e i = tabulate-cong (e i)

  hf : ∀ Y → coordsV (liftV Y) ≡ Y
  hf Y = vec-ext (λ i → trans (lookup∘tabulate _ i) (vec-ext (λ k →
    trans (lookup∘tabulate _ k) (trans (dot-cong (KB.Coord H k) (λ j → matR-lift Y i j)) (KC.coords-lift H (matR Y) i k)))))

  -- p Z: all rows of Z lie in ker H.
  p : Vec (V n) m → Bool
  p Z = does (all? (λ i → kernel? H (lookup (lookup Z i))))

  private
    true⇒ : ∀ {A : Set} (d : Dec A) → does d ≡ true → A
    true⇒ (yes a) _ = a
    true⇒ (no _) ()

    ⇒true : ∀ {A : Set} (d : Dec A) → A → does d ≡ true
    ⇒true (yes _) _ = refl
    ⇒true (no ¬a) a = Data.Empty.⊥-elim (¬a a)
      where import Data.Empty

  pf : ∀ Z → p Z ≡ true → liftV (coordsV Z) ≡ Z
  pf Z e = vec-ext (λ i → trans (lookup∘tabulate _ i) (vec-ext (λ j →
    trans (lookup∘tabulate _ j) (trans (dot-cong (KB.K H j) (λ k → matR-coords Z i k)) (KC.lift-coords H (matR Z) (true⇒ (all? (λ i → kernel? H (lookup (lookup Z i)))) e) i j)))))

  pt : ∀ Z → liftV (coordsV Z) ≡ Z → p Z ≡ true
  pt Z e = ⇒true (all? (λ i → kernel? H (lookup (lookup Z i)))) ker
    where
    ker : ∀ i → Kernel H (lookup (lookup Z i))
    ker i a = trans (dot-cong (H a) rowEq) (KC.lift-kernel H (matR (coordsV Z)) i a)
      where
      rowEq : ∀ j → lookup (lookup Z i) j ≡ KC.lift H (matR (coordsV Z)) i j
      rowEq j = trans (cong (λ (W : Vec (V n) m) → lookup (lookup W i) j) (sym e)) (matR-lift (coordsV Z) i j)

  private
    xs = PF.Finite.elements FA
    ys = PF.Finite.elements FB

    once′ : ∀ {k} (F : PF.Finite (Relation.Binary.PropositionalEquality.setoid (Vec (V k) m))) (Z : Vec (V k) m) →
      count (λ y → does (PF.Finite._≟_ F y Z)) (PF.Finite.elements F) ≡ 1
    once′ F Z = trans (Probability.FixedWeight.count-cong (λ y → PF.Finite.does-sym F y Z) (PF.Finite.elements F)) (PF.Finite.once F Z)

    module IS = Counting.InjectionSum (PF.Finite._≟_ FA) (PF.Finite._≟_ FB) liftV coordsV hf

  -- The number of lists of m rows of rank R in ker H equals the number of m × ν row lists of rank R.
  kernel-rows-count : ∀ R →
    total (λ Z → if p Z then indicator (does (Solve.rank (matR Z) NP.≟ R)) else 0) xs ≡ N m ν R
  kernel-rows-count R = trans (IS.injection-sum p pf pt (λ Z → indicator (does (Solve.rank (matR Z) NP.≟ R))) xs ys
      (λ Z → once′ FA Z) (λ Y → once′ FB Y))
    (Probability.FixedWeight.total-cong {g = λ Y → indicator (does (Solve.rank (matR (liftV Y)) NP.≟ R))}
      {h = λ Y → indicator (does (RC.rank Y NP.≟ R))}
      (λ Y → cong (λ r → indicator (does (r NP.≟ R))) (trans (rank-cong (matR-lift Y)) (trans (KC.lift-rank H (matR Y)) (sym (rank-toM Y))))) ys)
