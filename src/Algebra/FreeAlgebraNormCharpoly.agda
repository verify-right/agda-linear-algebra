{-# OPTIONS --safe --without-K #-}
-- The characteristic polynomial of multiplication by a: χ_a = det (X·I − M a) in R[X].
--
--   * `charpoly-eval`: χ_a(r) = N(r·1 − a);
--   * `charpoly-change`: χ does not depend on the basis.
-- Cayley–Hamilton for `M a` over a ring with propositional equality is `Matrix.CayleyHamilton`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter XIV, §3.
-- Related: Mathlib `Algebra.leftMulMatrix` and `Matrix.charpoly`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FreeAlgebraNormCharpoly {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Matrix.Base semiring using (Matrix; I; _·_; _≋_; sum)
open import Matrix.Determinant R using (det; det-cong)
import Matrix.Base
import Matrix.Determinant
open import Algebra.FiniteFree R
open import Algebra.FreeAlgebraNorm R
open import Algebra.FreeAlgebraNormBasis R
import Algebra.FreeAlgebraNormBasis
open import Algebra.FreeAlgebraNormBlock using (module Evaluation)
open Evaluation R hiding (_·_; +-cong)

private
  module A = CommutativeRing polyRing
  module PM = Matrix.Base A.semiring
  module PD = Matrix.Determinant polyRing

-- x·I − A, over any commutative ring.
module Shift {a b} (T : CommutativeRing a b) where
  private module T = CommutativeRing T
  open Matrix.Base T.semiring using () renaming (Matrix to Mat; I to 1ᴹ; _·_ to _∙_; _≋_ to _≈ᴹ_)
  open Matrix.Base T.semiring using () renaming (sum to Σᵀ; sum-cong-≋ to Σ-cong; *-distribˡ-sum to *-distribˡ-Σ)
  open import Algebra.Properties.CommutativeMonoid.Sum T.+-commutativeMonoid using (∑-distrib-+)
  open import Algebra.Properties.Ring T.ring using (-‿distribˡ-*; -‿distribʳ-*; -0#≈0#; -‿+-comm)
  open import Algebra.Properties.CommutativeSemigroup T.*-commutativeSemigroup using (x∙yz≈y∙xz)
  open import Relation.Binary.Reasoning.Setoid T.setoid

  shift : ∀ {n} → T.Carrier → Mat n n → Mat n n
  shift x A i j = x T.* 1ᴹ i j T.+ T.- A i j

  private
    Σ-neg : ∀ {n} (f : Fin n → T.Carrier) → Σᵀ {n} (λ i → T.- f i) T.≈ T.- Σᵀ {n} f
    Σ-neg {zero} f = T.sym -0#≈0#
    Σ-neg {suc n} f = T.trans (T.+-congˡ (Σ-neg (λ i → f (suc i)))) (-‿+-comm _ _)

  -- Q (x·I − A) P = x·I − Q A P when Q P = I.
  conjugate-shift : ∀ {n} (x : T.Carrier) (A P Q : Mat n n) → (Q ∙ P) ≈ᴹ 1ᴹ →
    (Q ∙ shift x A ∙ P) ≈ᴹ shift x (Q ∙ A ∙ P)
  conjugate-shift {n} x A P Q QP i j = begin
    Σᵀ {n} (λ t → (Q ∙ shift x A) i t T.* P t j)
      ≈⟨ Σ-cong {n} (λ t → T.*-congʳ (left i t)) ⟩
    Σᵀ {n} (λ t → (x T.* Q i t T.+ T.- (Q ∙ A) i t) T.* P t j)
      ≈⟨ Σ-cong {n} (λ t → T.trans (T.distribʳ _ _ _) (T.+-cong (T.*-assoc _ _ _) (T.sym (-‿distribˡ-* _ _)))) ⟩
    Σᵀ {n} (λ t → x T.* (Q i t T.* P t j) T.+ T.- ((Q ∙ A) i t T.* P t j))
      ≈⟨ ∑-distrib-+ {n} _ _ ⟩
    Σᵀ {n} (λ t → x T.* (Q i t T.* P t j)) T.+ Σᵀ {n} (λ t → T.- ((Q ∙ A) i t T.* P t j))
      ≈⟨ T.+-cong (T.trans (T.sym (*-distribˡ-Σ {n} x _)) (T.*-congˡ (QP i j))) (Σ-neg {n} _) ⟩
    shift x (Q ∙ A ∙ P) i j ∎
    where
    left : ∀ i t → (Q ∙ shift x A) i t T.≈ x T.* Q i t T.+ T.- (Q ∙ A) i t
    left i t = begin
      Σᵀ {n} (λ s → Q i s T.* shift x A s t)
        ≈⟨ Σ-cong {n} (λ s → T.trans (T.distribˡ _ _ _) (T.+-cong (x∙yz≈y∙xz _ _ _) (T.sym (-‿distribʳ-* _ _)))) ⟩
      Σᵀ {n} (λ s → x T.* (Q i s T.* 1ᴹ s t) T.+ T.- (Q i s T.* A s t))
        ≈⟨ ∑-distrib-+ {n} _ _ ⟩
      Σᵀ {n} (λ s → x T.* (Q i s T.* 1ᴹ s t)) T.+ Σᵀ {n} (λ s → T.- (Q i s T.* A s t))
        ≈⟨ T.+-cong (T.trans (T.sym (*-distribˡ-Σ {n} x _)) (T.*-congˡ (Matrix.Base.·-identityʳ T.semiring Q i t))) (Σ-neg {n} _) ⟩
      x T.* Q i t T.+ T.- (Q ∙ A) i t ∎

-- Constant matrices.
K : ∀ {m n} → Matrix m n → PM.Matrix m n
K A i j = const (A i j)

private
  const-cong : ∀ {a b} → a ≈ b → const a ≈ₚ const b
  const-cong e = coeffs λ { zero → e ; (suc d) → refl }

  const-sum : ∀ {n} (f : Fin n → Carrier) → PM.sum (λ i → const (f i)) ≈ₚ const (sum {n} f)
  const-sum {zero} f = coeffs λ { zero → refl ; (suc d) → refl }
  const-sum {suc n} f = A.+-congˡ {x = const (f zero)} (const-sum (λ i → f (suc i)))

  K-· : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) → K (A · B) PM.≋ (K A PM.· K B)
  K-· {n = n} A B i j = A.sym (A.trans (PM.sum-cong-≋ {n} (λ t → A.trans (*-const (const (A i t)) (B t j)) (const-cong (*-comm (B t j) (A i t))))) (const-sum (λ t → A i t * B t j)))

  K-I : ∀ {n} → K (I {n}) PM.≋ PM.I
  K-I zero zero = A.refl
  K-I zero (suc j) = coeffs λ { zero → refl ; (suc d) → refl }
  K-I (suc i) zero = coeffs λ { zero → refl ; (suc d) → refl }
  K-I (suc i) (suc j) = K-I i j

  eval-I : ∀ {n} (i j : Fin n) r → eval (PM.I i j) r ≈ I i j
  eval-I zero zero r = eval-const 1# r
  eval-I zero (suc j) r = refl
  eval-I (suc i) zero r = refl
  eval-I (suc i) (suc j) r = eval-I i j r

open Shift polyRing

module _ {n : ℕ} (T : Table n) where
  open Table T

  charpoly : El n → Poly
  charpoly a = PD.det (shift X (K (M T a)))

  charpoly-eval : ∀ a r → eval (charpoly a) r ≈ norm T (λ i → r * one i + - a i)
  charpoly-eval a r = trans (det-eval (shift X (K (M T a))) r)
    (det-cong {M = λ i j → eval (shift X (K (M T a)) i j) r} {N = M T (λ i → r * one i + - a i)} entry)
    where
    open import Algebra.Properties.Ring ring using (-1*x≈-x)
    open import Relation.Binary.Reasoning.Setoid setoid
    neg : ∀ i j → M T (λ t → - a t) i j ≈ - M T a i j
    neg i j = trans (M-cong T (λ t → sym (-1*x≈-x (a t))) i j) (trans (M-scale T (- 1#) a i j) (-1*x≈-x _))
    entry : ∀ i j → eval (shift X (K (M T a)) i j) r ≈ M T (λ i → r * one i + - a i) i j
    entry i j = begin
      eval (shift X (K (M T a)) i j) r
        ≈⟨ eval-+ (X *ₚ PM.I i j) (-ₚ const (M T a i j)) r ⟩
      eval (X *ₚ PM.I i j) r + eval (-ₚ const (M T a i j)) r
        ≈⟨ +-cong (eval-* X (PM.I i j) r) (eval-neg (const (M T a i j)) r) ⟩
      eval X r * eval (PM.I i j) r + - eval (const (M T a i j)) r
        ≈⟨ +-cong (*-cong eval-X (eval-I i j r)) (-‿cong (eval-const _ r)) ⟩
      r * I i j + - M T a i j
        ≈⟨ +-cong (M-scalar T r i j) (neg i j) ⟨
      M T (λ i → r * one i) i j + M T (λ t → - a t) i j
        ≈⟨ M-+ T (λ i → r * one i) (λ i → - a i) i j ⟨
      M T (λ i → r * one i + - a i) i j ∎
      where
      eval-X : eval X r ≈ r
      eval-X = trans (+-identityˡ _) (trans (*-congˡ (trans (+-congˡ (zeroʳ _)) (+-identityʳ _))) (*-identityʳ _))

  module _ (P Q : Matrix n n) (QP : (Q · P) ≋ I) (PQ : (P · Q) ≋ I) where

    private
      K-inverse : ∀ (A B : Matrix n n) → (A · B) ≋ I → (K A PM.· K B) PM.≋ PM.I
      K-inverse A B e i j = A.trans (A.sym (K-· A B i j)) (A.trans (const-cong (e i j)) (K-I i j))

      module Sim = Algebra.FreeAlgebraNormBasis.Similar polyRing (K P) (K Q) (K-inverse P Q PQ)

    charpoly-change : ∀ a →
      PD.det (shift X (K (M (change T P Q QP PQ) a))) ≈ₚ charpoly (_▹_ T P Q QP PQ P a)
    charpoly-change a =
      A.trans (PD.det-cong {M = shift X (K (M (change T P Q QP PQ) a))} {N = K Q PM.· shift X (K N) PM.· K P} similar)
        (Sim.det-similar (shift X (K N)))
      where
      N : Matrix n n
      N = M T (_▹_ T P Q QP PQ P a)
      lifted : K (M (change T P Q QP PQ) a) PM.≋ (K Q PM.· K N PM.· K P)
      lifted i j = A.trans (const-cong (M-change T P Q QP PQ a i j))
        (A.trans (K-· (Q · N) P i j) (PM.·-cong {A = K (Q · N)} {A′ = K Q PM.· K N} {B = K P} {B′ = K P} (K-· Q N) (λ _ _ → A.refl) i j))
      similar : shift X (K (M (change T P Q QP PQ) a)) PM.≋ (K Q PM.· shift X (K N) PM.· K P)
      similar i j = A.trans (A.+-congˡ (A.-‿cong (lifted i j)))
        (A.sym (conjugate-shift X (K N) (K P) (K Q) (K-inverse Q P QP) i j))
