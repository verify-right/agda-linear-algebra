{-# OPTIONS --safe --without-K #-}
-- Factorization certificates for witness hiding by constrained coins.
--
-- Over 𝔽_q let a view be  o + M·r  with coins r uniform on ker C, parametrized as r = N·u (N = kernel generators of C,
-- u uniform). Changing the witness shifts the offset by A·w. For witness differences spanned by the columns of W:
--   * `Certificate`: T with  A·W = M·N·T;
--   * `decide`: a certificate, or a column of A·W outside im (M·N) (`Obstruction`), by Gaussian elimination;
--   * `hides`: a certificate gives equal laws of the views with offsets o and o + A·W·z, for every z;
--   * `necessary`: equal laws for the offsets o and o + (column k of A·W), for all k, give a certificate;
--   * `obstructed`: an obstruction is a column whose shift changes the law.
-- Source: ePrint 2025/1085, Section 4.1, Theorem 4; ePrint 2026/2880, Appendix D.5 (joint-image criterion and converse).
-- The criterion is `LinearAlgebra.AffineView`; this module adds the decidable certificate for constrained coins.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.HidingCertificate {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Vec.Properties using (tabulate-cong)
open import Relation.Nullary using (¬_; does)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Counting.Finite using (vectors; count; count-bijection)
import Agda.Primitive
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; module Solve)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-congˡ)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-col)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ∙-assoc)
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution) renaming (decide to solve?)
open import LinearAlgebra.AffineView isField using (view; apply; same-law; converse)
open CommutativeRing Field using (_+_; +-group)
open import Algebra.Properties.Group +-group using () renaming (∙-cancelˡ to +-cancelˡ)

Law : ∀ {p m} → Matrix p m → Row p → Row p → Agda.Primitive.Setω
Law {p} {m} B o o′ = ∀ {t} {T : Pred (Vec (Fin q) p) t} (T? : Decidable T) →
  count (vectors q m) (λ x → T? (view o B x)) ≡ count (vectors q m) (λ x → T? (view o′ B x))

private
  all-or-one : ∀ {n} {P Q : Fin n → Set} → (∀ k → P k ⊎ Q k) → (∀ k → P k) ⊎ Σ (Fin n) Q
  all-or-one {zero} f = inj₁ (λ ())
  all-or-one {suc n} f with f zero | all-or-one (λ k → f (suc k))
  ... | inj₂ q₀ | _ = inj₂ (zero , q₀)
  ... | inj₁ _ | inj₂ (k , qk) = inj₂ (suc k , qk)
  ... | inj₁ p₀ | inj₁ ps = inj₁ (λ { zero → p₀ ; (suc k) → ps k })

module _ {c p m a w} (C : Matrix c m) (M : Matrix p m) (A : Matrix p a) (W : Matrix a w) where

  -- Coins r = N·u satisfy C·r = 0; the view is o + B·u.
  N : Matrix m (Solve.nullity C)
  N = K C

  B : Matrix p (Solve.nullity C)
  B = M ∙ N

  shift : Matrix p w
  shift = A ∙ W

  record Certificate : Set where
    field
      T : Matrix (Solve.nullity C) w
      factors : shift ≈ (B ∙ T)

  -- Column k of A·W is not in the image of M·N.
  Obstruction : Set
  Obstruction = Σ (Fin w) λ k → ∀ t → ¬ Solution B (λ i → shift i k) t

  decide : Certificate ⊎ Obstruction
  decide with all-or-one (λ k → solve? B (λ i → shift i k))
  ... | inj₁ sols = inj₁ (record { T = λ j k → proj₁ (sols k) j ; factors = λ i k → sym (proj₂ (sols k) i) })
  ... | inj₂ (k , none) = inj₂ (k , λ t s → none t s)

  offset : Row p → Row w → Row p
  offset o z i = o i + dot (shift i) z

  hides : Certificate → ∀ o z → Law B o (offset o z)
  hides cert o z T? = trans (same-law B o d T?) (count-offsets T?)
    where
    open Certificate cert renaming (T to U)
    d : Row (Solve.nullity C)
    d j = dot (U j) z
    eq : ∀ i → dot (B i) d ≡ dot (shift i) z
    eq i = trans (sym (∙-assoc B U (λ j (_ : Fin 1) → z j) i zero)) (dot-congˡ ((B ∙ U) i) (shift i) z (λ k → sym (factors i k)))
    count-offsets : Law B (λ i → o i + dot (B i) d) (offset o z)
    count-offsets T? = count-bijection (vectors q _) (λ x → T? (view (λ i → o i + dot (B i) d) B x)) (λ x → T? (view (offset o z) B x))
      (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
      (λ x → cong (λ v → does (T? v)) (tabulate-cong (λ i → cong (λ s → s + apply B x i) (cong (o i +_) (eq i)))))

  necessary : ∀ o → (∀ k → Law B o (λ i → o i + shift i k)) → Certificate
  necessary o laws with decide
  ... | inj₁ cert = cert
  ... | inj₂ (k , none) with converse B o (λ i → o i + shift i k) (laws k)
  ...   | x , e = ⊥-elim (none (lookup x) (λ i → +-cancelˡ (o i) _ _ (sym (e i))))

  obstructed : ∀ o (ob : Obstruction) → Law B o (λ i → o i + shift i (proj₁ ob)) → ⊥
  obstructed o (k , none) law with converse B o (λ i → o i + shift i k) law
  ... | x , e = none (lookup x) (λ i → +-cancelˡ (o i) _ _ (sym (e i)))

  -- A certificate is image inclusion im (A·W) ⊆ im (M·N); the factor is read off at unit vectors
  -- (the same argument as `Matrix.ImageFactorization.image⇒factor` in agda-probability, there over a semiring).
  Included : Set
  Included = ∀ z → Σ (Row (Solve.nullity C)) λ u → Solution B (λ i → dot (shift i) z) u

  certificate⇒included : Certificate → Included
  certificate⇒included cert z = (λ j → dot (U j) z) , λ i →
    trans (sym (∙-assoc B U (λ j (_ : Fin 1) → z j) i zero)) (dot-congˡ ((B ∙ U) i) (shift i) z (λ k → sym (factors i k)))
    where open Certificate cert renaming (T to U)

  included⇒certificate : Included → Certificate
  included⇒certificate inc = record
    { T = λ j k → proj₁ (inc (λ l → Id w l k)) j
    ; factors = λ i k → sym (trans (proj₂ (inc (λ l → Id w l k)) i) (dot-col (shift i) k)) }
