{-# OPTIONS --safe --without-K #-}
-- Residue transport of the Smith decomposition.
--
-- Let A be a square integer matrix with Smith certificate U A V = D (D diagonal, entries dᵢ). The columns
-- wᵢ = V eᵢ satisfy A wᵢ = dᵢ · (column i of U⁻¹), and they are independent modulo p because V has an
-- integral inverse. So for every modulus q, the vectors {wᵢ | q ∣ dᵢ} form a family
--   (1) inside the locus {w | A w ≡ 0 mod q}  (`in-locus`),
--   (2) independent modulo p                    (`independent`).
-- If the locus contains no independent family of more than δ vectors, then #{i | q ∣ dᵢ} ≤ δ
-- (`tail-bound`). This is the residue-space step of the determinant budget; the exponent
-- summation is `Arithmetic.TailCount.budget`.
-- Reference: the argument of TauCeti `Matrix.det_dvd_pow_sum_finrank_of_residue_bounds`
-- (SmithNormalForm/ResidueBounds.lean), for ℤ and the explicit certificate of `Integer.Smith`.
module Arithmetic.SmithResidue where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣n⇒∣m*n; ∣m⇒∣m*n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (does; Dec; yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.IdentityBlocks (CommutativeRing.semiring ZP.+-*-commutativeRing) using (I-same; I-off)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible; inverse; left; right; Equivalent)
open import Matrix.Corner ZP.+-*-commutativeRing using (corner)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith; ∣-sum)
open import Finite.Enum
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Arithmetic.PrimitiveKernel using (recover)
open import Arithmetic.DiagonalNecessity using (sum-single)

-- Smith matrices are diagonal.
diagonal : ∀ {m n} {D : Matrix m n} → Smith D → ∀ (i : Fin m) (j : Fin n) → toℕ i ≢ toℕ j → D i j ≡ + 0
diagonal (no-rows D) () j ne
diagonal (no-cols D) i () ne
diagonal (zeros D z) i j ne = z i j
diagonal (pivot d D e dv sm) zero zero ne = ⊥-elim (ne refl)
diagonal (pivot d D e dv sm) zero (suc j) ne = e zero (suc j)
diagonal (pivot d D e dv sm) (suc i) zero ne = e (suc i) zero
diagonal (pivot d D e dv sm) (suc i) (suc j) ne = trans (e (suc i) (suc j)) (diagonal sm i j (λ q → ne (cong ℕ.suc q)))

-- A family of c vectors is independent modulo p, and lies in the locus {w | A w ≡ 0 mod q}.
Indep : ∀ {n c} → ℤ → (Fin c → Fin n → ℤ) → Set
Indep {n} {c} p w = ∀ (γ : Fin c → ℤ) → (∀ l → p ∣ sum (λ u → γ u ℤ.* w u l)) → ∀ u → p ∣ γ u

InLocus : ∀ {n c} → Matrix n n → ℤ → (Fin c → Fin n → ℤ) → Set
InLocus A q w = ∀ u r → q ∣ sum (λ l → A r l ℤ.* w u l)

-- Hypothesis: the locus {w | A w ≡ 0 mod q} contains no independent family of more than δ vectors.
Bound : ∀ {n} → Matrix n n → ℤ → ℤ → ℕ → Set
Bound {n} A p q δ = ∀ c (w : Fin c → Fin n → ℤ) → Indep p w → InLocus A q w → c ≤ δ

open import Data.Integer.Divisibility.Signed using (_∣?_)

dec⇒ : ∀ {P : Set} (x : Dec P) → does x ≡ true → P
dec⇒ (yes pr) _ = pr

module _ {n} (A : Matrix n n) (p q : ℤ) where
  private
    r = smith A
    Dm = Result.D r
    module E′ = Equivalent (Result.equivalent r)
    U = E′.left-factor
    V = E′.right-factor
    LI = E′.left-invertible
    RI = E′.right-invertible
    Ui = inverse LI
    Vi = inverse RI

  -- The diagonal entries dᵢ of the Smith form of A.
  d : Fin n → ℤ
  d i = Dm i i

  S : Fin n → Bool
  S i = does (q ∣? d i)

  private
    S⇒∣ : ∀ {i} → S i ≡ true → q ∣ d i
    S⇒∣ {i} h = dec⇒ (q ∣? d i) h

    column : ∀ rr i → sum (λ l → A rr l ℤ.* V l i) ≡ Ui rr i ℤ.* d i
    column rr i = trans (recover A U V LI rr i)
      (trans (sum-cong-≋ {n} (λ k → cong (Ui rr k ℤ.*_) (E′.certificate k i)))
             (sum-single i (λ k → Ui rr k ℤ.* Dm k i) (λ k ne → trans (cong (Ui rr k ℤ.*_) (diagonal (Result.normal r) k i (λ e → ne (Data.Fin.Properties.toℕ-injective e)))) (ZP.*-zeroʳ (Ui rr k)))))

  EQ : Enumeration S
  EQ = enum S

  -- The number of Smith entries divisible by q.
  count : ℕ
  count = Enumeration.n EQ

  family : Fin count → Fin n → ℤ
  family u l = V l (Enumeration.elt EQ u)

  in-locus : InLocus A q family
  in-locus u rr = E.subst (q ∣_) (sym (column rr (Enumeration.elt EQ u)))
    (∣n⇒∣m*n (Ui rr (Enumeration.elt EQ u)) (S⇒∣ (Enumeration.in-S EQ u)))

  independent : Indep p family
  independent γ h u₀ = E.subst (p ∣_) extract (∣-sum p _ (λ l → ∣n⇒∣m*n (Vi e₀ l) (h l)))
    where
    e₀ = Enumeration.elt EQ u₀
    eq : ∀ u → Fin count
    eq u = u
    -- Σₗ Vi(e₀,l) · Σᵤ γᵤ V(l,eᵤ) = Σᵤ γᵤ (Vi·V)(e₀,eᵤ) = γ_{u₀}
    extract : sum (λ l → Vi e₀ l ℤ.* sum (λ u → γ u ℤ.* family u l)) ≡ γ u₀
    extract =
      trans (sum-cong-≋ {n} (λ l → *-distribˡ-sum {count} (Vi e₀ l) (λ u → γ u ℤ.* family u l)))
        (trans (∑-comm {n} {count} (λ l u → Vi e₀ l ℤ.* (γ u ℤ.* family u l)))
          (trans (sum-cong-≋ {count} (λ u → trans (sum-cong-≋ {n} (λ l → swap3 (Vi e₀ l) (γ u) (V l (Enumeration.elt EQ u))))
                     (trans (sym (*-distribˡ-sum {n} (γ u) (λ l → Vi e₀ l ℤ.* V l (Enumeration.elt EQ u))))
                            (cong (γ u ℤ.*_) (left RI e₀ (Enumeration.elt EQ u))))))
            (trans (sum-single u₀ (λ u → γ u ℤ.* I e₀ (Enumeration.elt EQ u)) (λ w ne → trans (cong (γ w ℤ.*_) (I-off _ _ (λ e → ne (Enumeration.inj EQ (sym e))))) (ZP.*-zeroʳ (γ w))))
                   (trans (cong (γ u₀ ℤ.*_) (I-same e₀)) (ZP.*-identityʳ (γ u₀))))))
      where
      swap3 : ∀ x y z → x ℤ.* (y ℤ.* z) ≡ y ℤ.* (x ℤ.* z)
      swap3 = solve-∀

  -- Residue bound: #{i | q ∣ dᵢ} ≤ δ.
  tail-bound : ∀ {δ} → Bound A p q δ → count ≤ δ
  tail-bound b = b count family independent in-locus
