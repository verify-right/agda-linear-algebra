{-# OPTIONS --safe --without-K #-}
-- The bilinear form of a rational matrix and its diagonalisations.
--   bil G x y = xᵀGy, with the laws required by `Matrix.SymmetricForm`
--   diagonal-bil : G = L·diag(d)·Lᵀ implies xᵀGy = Σⱼ dⱼ (xᵀL)ⱼ (yᵀL)ⱼ
--   one-positive-reverse : if at most one dⱼ is positive and xᵀGx > 0 then
--                          (xᵀGx)(yᵀGy) ≤ (xᵀGy)²
-- The second uses the coordinate (xᵀL)ⱼ₀ of the positive weight as the linear
-- functional of `reverse-cauchy-schwarz`; L need not be square or invertible.
-- For commutative ordered rings, the diagonal value of `diagonal-bil` is the
-- identity `quadratic` of `Matrix.LDLCertificate` in agda-math, which depends
-- on this library.
-- Everything except the statements with a strict inequality is the ℚ
-- instance of `Matrix.OrderedSymmetricFormDiagonal`.
module Matrix.DiagonalForm where

open import Data.Rational.Base
open import Data.Rational.Properties using (<-irrefl; <-≤-trans)
open import Relation.Nullary using (¬_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Matrix.SymmetricForm
import Matrix.OrderedSymmetricFormDiagonal as Ordered
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)

private
  strict : ∀ {p q} → p < q → ¬ q ≤ p
  strict p<q q≤p = <-irrefl refl (<-≤-trans p<q q≤p)

private
  module D = Ordered ℚ-field
  variable m n : ℕ

open D public using
  (dot; dot-congˡ; dot-congʳ; dot-comm; dot-+ˡ; dot-*ˡ; dot-assoc; Symmetric; bil; form; _⊕_; _⊙_; bil-sym;
   Factors; coord; factors-sym; diagonal-bil; sum-nonpos)

-- The laws of `Matrix.SymmetricForm` for a symmetric matrix.
module MatrixForm {n} (G : Fin n → Fin n → ℚ) (s : Symmetric G) =
  Form {V = Fin n → ℚ} _⊕_ _⊙_ (bil G) (bil-sym G s)
    (λ x y z → dot-+ˡ x y (λ i → dot (G i) z))
    (λ t x z → dot-*ˡ t x (λ i → dot (G i) z))

-- At most one positive weight, at j₀.
one-positive-reverse : {G : Fin n → Fin n → ℚ} {L : Fin n → Fin m → ℚ} {d : Fin m → ℚ} → Factors G L d →
  (j₀ : Fin m) → (∀ j → j ≢ j₀ → d j ≤ 0ℚ) →
  ∀ x y → 0ℚ < form G x → form G x * form G y ≤ bil G x y * bil G x y
one-positive-reverse {L = L} {d} f j₀ rest x y pos =
  D.one-positive-reverse {L = L} {d} f j₀ rest x y (strict pos)
