{-# OPTIONS --safe --without-K #-}
-- The determinant of a block matrix whose blocks represent elements of a commutative ring.
--
-- Let φ : S → Mat_n(T) be a homomorphism of rings, S and T commutative, and for N ∈ Mat_m(S) let
-- Φ N ∈ Mat_{mn}(T) have the blocks φ(N_ij). Then
--     det (Φ N) = det (φ (det N))                                    (`det-blocks`).
-- Proof, by induction on m. Write N = [b r; c D] and U = [1 −r; 0 b·I]. Then N·U = [b 0; c E] is block
-- triangular, so det(Φ N)·δᵐ = det(φ (det N))·δᵐ with δ = det(φ b). To cancel δᵐ, replace b by
-- 1 + X·(b − 1) over S[X] and T[X]: there δ has constant coefficient 1, so it is not a zero divisor.
-- Then evaluate at X = 1. No inverse of b is used.
-- Reference: J. R. Silvester, "Determinants of block matrices", Math. Gazette 84 (2000) 460–467,
--   Theorem 1 (https://doi.org/10.2307/3620776); N. Bourbaki, Algèbre, Chap. III, §9.4, Lemma 1.
--   Silvester cancels with a characteristic polynomial; the constant coefficient here avoids leading terms.
-- Related: Mathlib `Matrix.det_det` and `Algebra.norm_norm` (Mathlib/RingTheory/Norm/Transitivity.lean).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FreeAlgebraNormBlock where

open import Level using (Level; _⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
import Matrix.Determinant
import Matrix.Determinant.Hom
import Algebra.Properties.Ring as RingProperties

import Matrix.Base
import Polynomial.ListRing

-- A ring homomorphism from S to the n × n matrices over T.
module _ {c ℓ : Level} (n : ℕ) (S T : CommutativeRing c ℓ) where
  private
    module S = CommutativeRing S
    module T = CommutativeRing T
  open Matrix.Base T.semiring using (Matrix; _·_; I; _≋_)

  record Representation : Set (c ⊔ ℓ) where
    field
      φ : S.Carrier → Matrix n n
      φ-cong : ∀ {x y} → x S.≈ y → φ x ≋ φ y
      φ-+ : ∀ x y → φ (x S.+ y) ≋ (λ k l → φ x k l T.+ φ y k l)
      φ-* : ∀ x y → φ (x S.* y) ≋ (φ x · φ y)
      φ-1 : φ S.1# ≋ I

module Blocks {c ℓ} {n : ℕ} {S T : CommutativeRing c ℓ} (ρ : Representation n S T) where
  open Representation ρ public
  private
    module S = CommutativeRing S
  open CommutativeRing T hiding (zero)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; sum; sum-cong-≋)
  open import Matrix.Determinant T using (det; det-cong; det-identity; det-mul)
  open import Matrix.Determinant.BlockTriangular T using (det-ut; det-lt)
  open import Matrix.BlockCat semiring using (vcat; hcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; vcat-cong; hcat-cong)
  open import Matrix.Kronecker commutativeSemiring using (sum-combine)
  open import Algebra.Properties.Semiring.Exp semiring using (_^_)
  private
    module SM = Matrix.Base S.semiring
    module TM = Matrix.Base semiring

  φ-0 : ∀ k l → φ S.0# k l ≈ 0#
  φ-0 k l = RingProperties.+-cancelˡ ring (φ S.0# k l) (φ S.0# k l) 0#
    (trans (sym (φ-+ S.0# S.0# k l)) (trans (φ-cong (S.+-identityˡ S.0#) k l) (sym (+-identityʳ _))))

  φ-sum : ∀ {m} (f : Fin m → S.Carrier) k l → φ (SM.sum f) k l ≈ sum {m} (λ t → φ (f t) k l)
  φ-sum {zero} f k l = φ-0 k l
  φ-sum {suc m} f k l = trans (φ-+ _ _ k l) (+-congˡ (φ-sum (λ t → f (suc t)) k l))

  -- δ x = det (φ x).
  δ : S.Carrier → Carrier
  δ x = det (φ x)

  δ-cong : ∀ {x y} → x S.≈ y → δ x ≈ δ y
  δ-cong {x} {y} e = det-cong {M = φ x} {N = φ y} (φ-cong e)

  δ-* : ∀ x y → δ (x S.* y) ≈ δ x * δ y
  δ-* x y = trans (det-cong {M = φ (x S.* y)} {N = φ x · φ y} (φ-* x y)) (det-mul (φ x) (φ y))

  δ-1 : δ S.1# ≈ 1#
  δ-1 = trans (det-cong {M = φ S.1#} {N = I {n}} φ-1) (det-identity n)

  open import Algebra.Properties.Semiring.Exp S.semiring using () renaming (_^_ to _^ˢ_)

  δ-^ : ∀ x m → δ (x ^ˢ m) ≈ δ x ^ m
  δ-^ x zero = δ-1
  δ-^ x (suc m) = trans (δ-* _ _) (*-congˡ (δ-^ x m))

  private
    entryAt : ∀ {m} → (Fin m → Fin m → S.Carrier) → Fin m × Fin n → Fin m × Fin n → Carrier
    entryAt N (i , k) (j , l) = φ (N i j) k l

  Φ : ∀ {m} → SM.Matrix m m → Matrix (m ℕ.* n) (m ℕ.* n)
  Φ {m} N x y = entryAt N (remQuot {m} n x) (remQuot {m} n y)

  Φ-entry : ∀ {m} (N : SM.Matrix m m) i j k l → Φ N (combine i k) (combine j l) P.≡ φ (N i j) k l
  Φ-entry N i j k l = P.cong₂ (entryAt N) (remQuot-combine i k) (remQuot-combine j l)

  Φ-cong : ∀ {m} {M N : SM.Matrix m m} → (∀ i j → M i j S.≈ N i j) → Φ M ≋ Φ N
  Φ-cong {m} e x y = φ-cong (e _ _) _ _

  Φ-mul : ∀ {m} (A B : SM.Matrix m m) → Φ (A SM.· B) ≋ (Φ A · Φ B)
  Φ-mul {m} A B x y = begin
    φ ((A SM.· B) i j) k l
      ≈⟨ φ-sum (λ t → A i t S.* B t j) k l ⟩
    sum {m} (λ t → φ (A i t S.* B t j) k l)
      ≈⟨ sum-cong-≋ {m} (λ t → φ-* _ _ k l) ⟩
    sum {m} (λ t → sum {n} (λ s → φ (A i t) k s * φ (B t j) s l))
      ≈⟨ sum-cong-≋ {m} (λ t → sum-cong-≋ {n} (λ s → *-cong
           (reflexive (P.sym (P.cong (entryAt A (remQuot {m} n x)) (remQuot-combine t s))))
           (reflexive (P.sym (P.cong (λ p → entryAt B p (remQuot {m} n y)) (remQuot-combine t s)))))) ⟩
    sum {m} (λ t → sum {n} (λ s → Φ A x (combine t s) * Φ B (combine t s) y))
      ≈⟨ sum-combine m (λ z → Φ A x z * Φ B z y) ⟨
    (Φ A · Φ B) x y ∎
    where
    i = proj₁ (remQuot {m} n x)
    k = proj₂ (remQuot {m} n x)
    j = proj₁ (remQuot {m} n y)
    l = proj₂ (remQuot {m} n y)

  -- The first block row and column split off.
  private
    module Split {m} (N : SM.Matrix (suc m) (suc m)) where
      minor : SM.Matrix m m
      minor i j = N (suc i) (suc j)

      A : Matrix n n
      A = φ (N zero zero)
      B : Matrix n (m ℕ.* n)
      B k y = Φ N (k ↑ˡ (m ℕ.* n)) (n ↑ʳ y)
      C : Matrix (m ℕ.* n) n
      C x l = Φ N (n ↑ʳ x) (l ↑ˡ (m ℕ.* n))
      D : Matrix (m ℕ.* n) (m ℕ.* n)
      D x y = Φ N (n ↑ʳ x) (n ↑ʳ y)

      top : ∀ k l → Φ N (k ↑ˡ (m ℕ.* n)) (l ↑ˡ (m ℕ.* n)) ≈ A k l
      top k l = reflexive (Φ-entry N zero zero k l)

      cut : Φ N ≋ vcat (hcat A B) (hcat C D)
      cut x y = fin-cases n (m ℕ.* n) (λ x → ∀ y → Φ N x y ≈ vcat (hcat A B) (hcat C D) x y)
        (λ k → fin-cases n (m ℕ.* n) _
          (λ l → trans (top k l) (reflexive (P.sym (P.trans (vcat-↑ˡ (hcat A B) (hcat C D) k _) (hcat-↑ˡ A B k l)))))
          (λ y → reflexive (P.sym (P.trans (vcat-↑ˡ (hcat A B) (hcat C D) k _) (hcat-↑ʳ A B k y)))))
        (λ x → fin-cases n (m ℕ.* n) _
          (λ l → reflexive (P.sym (P.trans (vcat-↑ʳ (hcat A B) (hcat C D) x _) (hcat-↑ˡ C D x l))))
          (λ y → reflexive (P.sym (P.trans (vcat-↑ʳ (hcat A B) (hcat C D) x _) (hcat-↑ʳ C D x y)))))
        x y

      lower : D ≋ Φ minor
      lower x y = begin
        D x y
          ≈⟨ reflexive (P.cong₂ (λ a b → Φ N (n ↑ʳ a) (n ↑ʳ b)) (P.sym (combine-remQuot {m} n x)) (P.sym (combine-remQuot {m} n y))) ⟩
        Φ N (combine (suc (proj₁ qx)) (proj₂ qx)) (combine (suc (proj₁ qy)) (proj₂ qy))
          ≈⟨ reflexive (Φ-entry N (suc (proj₁ qx)) (suc (proj₁ qy)) (proj₂ qx) (proj₂ qy)) ⟩
        Φ minor x y ∎
        where
        qx = remQuot {m} n x
        qy = remQuot {m} n y

      C-zero : (∀ i → N (suc i) zero S.≈ S.0#) → ∀ x l → C x l ≈ 0#
      C-zero h x l = begin
        C x l
          ≈⟨ reflexive (P.cong (λ a → Φ N (n ↑ʳ a) (l ↑ˡ (m ℕ.* n))) (P.sym (combine-remQuot {m} n x))) ⟩
        Φ N (combine (suc (proj₁ q)) (proj₂ q)) (combine {suc m} zero l)
          ≈⟨ reflexive (Φ-entry N (suc (proj₁ q)) zero (proj₂ q) l) ⟩
        φ (N (suc (proj₁ q)) zero) (proj₂ q) l
          ≈⟨ trans (φ-cong (h _) _ _) (φ-0 _ _) ⟩
        0# ∎
        where q = remQuot {m} n x

      B-zero : (∀ j → N zero (suc j) S.≈ S.0#) → ∀ k y → B k y ≈ 0#
      B-zero h k y = begin
        B k y
          ≈⟨ reflexive (P.cong (λ a → Φ N (k ↑ˡ (m ℕ.* n)) (n ↑ʳ a)) (P.sym (combine-remQuot {m} n y))) ⟩
        Φ N (combine {suc m} zero k) (combine (suc (proj₁ q)) (proj₂ q))
          ≈⟨ reflexive (Φ-entry N zero (suc (proj₁ q)) k (proj₂ q)) ⟩
        φ (N zero (suc (proj₁ q))) k (proj₂ q)
          ≈⟨ trans (φ-cong (h _) _ _) (φ-0 _ _) ⟩
        0# ∎
        where q = remQuot {m} n y

  -- Block triangular matrices.
  det-first-column : ∀ {m} (N : SM.Matrix (suc m) (suc m)) → (∀ i → N (suc i) zero S.≈ S.0#) →
    det (Φ N) ≈ δ (N zero zero) * det (Φ (λ i j → N (suc i) (suc j)))
  det-first-column {m} N h = begin
    det (Φ N)
      ≈⟨ det-cong {M = Φ N} {N = vcat (hcat A B) (hcat (λ _ _ → 0#) D)} shape ⟩
    det (vcat (hcat A B) (hcat (λ _ _ → 0#) D))
      ≈⟨ det-ut A B D ⟩
    det A * det D
      ≈⟨ *-congˡ (det-cong {M = D} {N = Φ minor} lower) ⟩
    δ (N zero zero) * det (Φ minor) ∎
    where
    open Split N
    shape : Φ N ≋ vcat (hcat A B) (hcat (λ _ _ → 0#) D)
    shape x y = trans (cut x y) (vcat-cong {A = hcat A B} (λ _ _ → refl) (hcat-cong {B = D} (C-zero h) (λ _ _ → refl)) x y)

  det-first-row : ∀ {m} (N : SM.Matrix (suc m) (suc m)) → (∀ j → N zero (suc j) S.≈ S.0#) →
    det (Φ N) ≈ δ (N zero zero) * det (Φ (λ i j → N (suc i) (suc j)))
  det-first-row {m} N h = begin
    det (Φ N)
      ≈⟨ det-cong {M = Φ N} {N = vcat (hcat A (λ _ _ → 0#)) (hcat C D)} shape ⟩
    det (vcat (hcat A (λ _ _ → 0#)) (hcat C D))
      ≈⟨ det-lt A C D ⟩
    det A * det D
      ≈⟨ *-congˡ (det-cong {M = D} {N = Φ minor} lower) ⟩
    δ (N zero zero) * det (Φ minor) ∎
    where
    open Split N
    shape : Φ N ≋ vcat (hcat A (λ _ _ → 0#)) (hcat C D)
    shape x y = trans (cut x y) (vcat-cong {B = hcat C D} (hcat-cong {A = A} (λ _ _ → refl) (B-zero h)) (λ _ _ → refl) x y)

  -- The block diagonal matrix b·I.
  det-diagonal : ∀ m (b : S.Carrier) → det (Φ {m} (λ i j → b S.* SM.I i j)) ≈ δ b ^ m
  det-diagonal zero b = det-identity zero
  det-diagonal (suc m) b = trans (det-first-row (λ i j → b S.* SM.I i j) (λ j → S.zeroʳ b))
    (*-cong (δ-cong (S.*-identityʳ b)) (det-diagonal m b))

  Regular : Carrier → Set (c ⊔ ℓ)
  Regular d = ∀ x y → x * d ≈ y * d → x ≈ y

  regular-^ : ∀ {d} → Regular d → ∀ m → Regular (d ^ m)
  regular-^ r zero x y e = trans (sym (*-identityʳ x)) (trans e (*-identityʳ y))
  regular-^ {d} r (suc m) x y e = r x y (regular-^ r m (x * d) (y * d) (trans (*-assoc x d _) (trans e (sym (*-assoc y d _)))))

  private
    module Sᴿ where
      open import Matrix.Determinant S public using (det; det-mul)
      open import Matrix.Determinant.Block S public using (det-block)
      open import Matrix.Determinant.Transpose S public using (det-transpose)
      open import Algebra.FreeAlgebraNorm S public using (det-scalar)

  -- The induction step when the pivot block has a regular determinant.
  step : ∀ {m} → (∀ (E : SM.Matrix m m) → det (Φ E) ≈ δ (Sᴿ.det E)) →
    (N : SM.Matrix (suc m) (suc m)) → Regular (δ (N zero zero)) → det (Φ N) ≈ δ (Sᴿ.det N)
  step {m} ih N reg = regular-^ reg m _ _ (begin
    det (Φ N) * δ b ^ m              ≈⟨ *-congˡ ΦU ⟨
    det (Φ N) * det (Φ U)            ≈⟨ det-mul (Φ N) (Φ U) ⟨
    det (Φ N · Φ U)                  ≈⟨ det-cong {M = Φ L} {N = Φ N · Φ U} (Φ-mul N U) ⟨
    det (Φ L)                        ≈⟨ det-first-row L row ⟩
    δ (L zero zero) * det (Φ E)      ≈⟨ *-cong (δ-cong corner) (ih E) ⟩
    δ b * δ (Sᴿ.det E)               ≈⟨ δ-* b (Sᴿ.det E) ⟨
    δ (b S.* Sᴿ.det E)               ≈⟨ δ-cong inS ⟨
    δ (Sᴿ.det N S.* b ^ˢ m)          ≈⟨ trans (δ-* _ _) (*-congˡ (δ-^ b m)) ⟩
    δ (Sᴿ.det N) * δ b ^ m           ∎)
    where
    b = N zero zero
    U : SM.Matrix (suc m) (suc m)
    U zero zero = S.1#
    U zero (suc j) = S.- N zero (suc j)
    U (suc i) zero = S.0#
    U (suc i) (suc j) = b S.* SM.I i j
    L = N SM.· U
    E : SM.Matrix m m
    E i j = L (suc i) (suc j)

    corner : L zero zero S.≈ b
    corner = S.trans (S.+-cong (S.*-identityʳ b) (S.trans (SM.sum-cong-≋ {m} (λ k → S.zeroʳ (N zero (suc k)))) (SM.sum-zero m))) (S.+-identityʳ b)

    row : ∀ j → L zero (suc j) S.≈ S.0#
    row j = S.trans (S.+-cong (S.sym (RingProperties.-‿distribʳ-* S.ring b (N zero (suc j))))
      (S.trans (SM.sum-cong-≋ {m} (λ k → S.trans (S.sym (S.*-assoc _ _ _)) (S.refl)))
        (S.trans (SM.delta-right j (λ k → N zero (suc k) S.* b)) (S.*-comm _ _))))
      (S.-‿inverseˡ _)

    ΦU : det (Φ U) ≈ δ b ^ m
    ΦU = trans (det-first-column U (λ i → S.refl)) (trans (*-cong δ-1 (det-diagonal m b)) (*-identityˡ _))

    detU : Sᴿ.det U S.≈ b ^ˢ m
    detU = S.trans (Sᴿ.det-block U (λ i → S.refl)) (S.trans (S.*-identityˡ _) (Sᴿ.det-scalar {m} b))

    detL : Sᴿ.det L S.≈ b S.* Sᴿ.det E
    detL = S.trans (S.sym (Sᴿ.det-transpose L)) (S.trans (Sᴿ.det-block (λ i j → L j i) row)
      (S.*-cong corner (Sᴿ.det-transpose E)))

    inS : Sᴿ.det N S.* b ^ˢ m S.≈ b S.* Sᴿ.det E
    inS = S.trans (S.*-congˡ (S.sym detU)) (S.trans (S.sym (Sᴿ.det-mul N U)) detL)

------------------------------------------------------------------------
-- Polynomials: the representation over S[X] → Mat_n(T[X]), and evaluation.

module _ where
  module Evaluation {c ℓ} (R : CommutativeRing c ℓ) where
    open CommutativeRing R hiding (zero)
    open import Polynomial.ListRing R public
      hiding (*-congˡ; *-congʳ; *-cong; *-comm; *-assoc; *-distribˡ; *-distribʳ; *-identityˡ; *-identityʳ; +-comm)
    private module L = Polynomial.ListRing R
    open import Algebra.Morphism.Structures using (IsRingHomomorphism)

    eval-hom : ∀ x → IsRingHomomorphism (CommutativeRing.rawRing polyRing) rawRing (λ p → eval p x)
    eval-hom x = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record
              { isRelHomomorphism = record { cong = eval-cong x }
              ; homo = λ p q → eval-+ p q x }
            ; ε-homo = refl }
          ; *-homo = λ p q → eval-* p q x }
        ; 1#-homo = eval-const 1# x }
      ; -‿homo = λ p → eval-neg p x }

    det-eval : ∀ {m} (A : Fin m → Fin m → Poly) x →
      eval (Matrix.Determinant.det polyRing A) x ≈ Matrix.Determinant.det R (λ i j → eval (A i j) x)
    det-eval A x = Hom.det-hom A
      where
      module Hom = Matrix.Determinant.Hom polyRing R (λ p → eval p x) (eval-hom x)

    -- A polynomial with constant coefficient 1 is not a zero divisor.
    cancel-zero : ∀ q → coeff q 0 ≈ 1# → ∀ p → p *ₚ q ≈ₚ [] → p ≈ₚ []
    cancel-zero q q0 [] _ = ≈-refl
    cancel-zero q q0 (a ∷ p) e = coeffs go
      where
      a≈0 : a ≈ 0#
      a≈0 = trans (sym (trans (coeff-*-cons a p q 0) (trans (+-identityʳ _) (trans (*-congˡ q0) (*-identityʳ a))))) (at e 0)
      tail : p *ₚ q ≈ₚ []
      tail = coeffs λ n → trans (sym (trans (coeff-*-cons a p q (suc n)) (trans (+-congʳ (trans (*-congʳ a≈0) (zeroˡ _))) (+-identityˡ _)))) (at e (suc n))
      ih = cancel-zero q q0 p tail
      go : ∀ n → coeff (a ∷ p) n ≈ 0#
      go zero = a≈0
      go (suc n) = at ih n

    regular : ∀ q → coeff q 0 ≈ 1# → ∀ x y → x *ₚ q ≈ₚ y *ₚ q → x ≈ₚ y
    regular q q0 x y e = sub-zero x y (cancel-zero q q0 _ (A.trans (L.*-distribʳ x (-ₚ y) q)
      (A.trans (A.+-cong e (A.sym (RingProperties.-‿distribˡ-* A.ring y q))) (A.-‿inverseʳ (y *ₚ q)))))
      where module A = CommutativeRing polyRing

  module Extend {c ℓ} {n : ℕ} {S T : CommutativeRing c ℓ} (ρ : Representation n S T) where
    open Blocks ρ using (φ; φ-cong; φ-+; φ-*; φ-1; φ-0)
    private
      module S = CommutativeRing S
      module PS = Evaluation S
      module PT = Evaluation T
    open CommutativeRing T hiding (zero)
    open import Relation.Binary.Reasoning.Setoid setoid
    open import Matrix.Base semiring using (Matrix; _·_; I; sum; sum-cong-≋; sum-zero)
    open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
    private
      module PM = Matrix.Base (CommutativeRing.semiring PT.polyRing)

    φX : PS.Poly → PM.Matrix n n
    φX p k l = map (λ s → φ s k l) p

    coeff-φX : ∀ p k l d → PT.coeff (φX p k l) d ≈ φ (PS.coeff p d) k l
    coeff-φX [] k l d = sym (φ-0 k l)
    coeff-φX (a ∷ p) k l zero = refl
    coeff-φX (a ∷ p) k l (suc d) = coeff-φX p k l d

    coeff-sum : ∀ {m} (f : Fin m → PT.Poly) d → PT.coeff (PM.sum f) d ≈ sum {m} (λ t → PT.coeff (f t) d)
    coeff-sum {zero} f d = refl
    coeff-sum {suc m} f d = trans (PT.coeff-+ (f zero) _ d) (+-congˡ (coeff-sum (λ t → f (suc t)) d))

    coeff-I : ∀ {m} (k l : Fin m) → PT.coeff (PM.I k l) 0 ≈ I k l
    coeff-I zero zero = refl
    coeff-I zero (suc l) = refl
    coeff-I (suc k) zero = refl
    coeff-I (suc k) (suc l) = coeff-I k l

    coeff-I-suc : ∀ {m} (k l : Fin m) d → PT.coeff (PM.I k l) (suc d) ≈ 0#
    coeff-I-suc zero zero d = refl
    coeff-I-suc zero (suc l) d = refl
    coeff-I-suc (suc k) zero d = refl
    coeff-I-suc (suc k) (suc l) d = coeff-I-suc k l d

    product : ∀ p q k l d → φ (PS.coeff (p PS.*ₚ q) d) k l ≈ sum {n} (λ s → PT.coeff (φX p k s PT.*ₚ φX q s l) d)
    product [] q k l d = trans (φ-0 k l) (sym (sum-zero n))
    product (a ∷ p) q k l d = begin
      φ (PS.coeff ((a ∷ p) PS.*ₚ q) d) k l
        ≈⟨ φ-cong (PS.coeff-*-cons a p q d) k l ⟩
      φ (a S.* PS.coeff q d S.+ PS.coeff (S.0# ∷ (p PS.*ₚ q)) d) k l
        ≈⟨ φ-+ _ _ k l ⟩
      φ (a S.* PS.coeff q d) k l + φ (PS.coeff (S.0# ∷ (p PS.*ₚ q)) d) k l
        ≈⟨ +-cong (φ-* _ _ k l) (shifted d) ⟩
      sum {n} (λ s → φ a k s * φ (PS.coeff q d) s l) + sum {n} (λ s → PT.coeff (0# ∷ (φX p k s PT.*ₚ φX q s l)) d)
        ≈⟨ ∑-distrib-+ {n} (λ s → φ a k s * φ (PS.coeff q d) s l) (λ s → PT.coeff (0# ∷ (φX p k s PT.*ₚ φX q s l)) d) ⟨
      sum {n} (λ s → φ a k s * φ (PS.coeff q d) s l + PT.coeff (0# ∷ (φX p k s PT.*ₚ φX q s l)) d)
        ≈⟨ sum-cong-≋ {n} (λ s → sym (trans (PT.coeff-*-cons (φ a k s) (φX p k s) (φX q s l) d) (+-congʳ (*-congˡ (coeff-φX q s l d))))) ⟩
      sum {n} (λ s → PT.coeff (φX (a ∷ p) k s PT.*ₚ φX q s l) d) ∎
      where
      shifted : ∀ d → φ (PS.coeff (S.0# ∷ (p PS.*ₚ q)) d) k l ≈ sum {n} (λ s → PT.coeff (0# ∷ (φX p k s PT.*ₚ φX q s l)) d)
      shifted zero = trans (φ-0 k l) (sym (sum-zero n))
      shifted (suc d) = product p q k l d

    extend : Representation n PS.polyRing PT.polyRing
    extend = record
      { φ = φX
      ; φ-cong = λ {p} {q} e k l → PT.coeffs λ d → trans (coeff-φX p k l d) (trans (φ-cong (PS.at e d) k l) (sym (coeff-φX q k l d)))
      ; φ-+ = λ p q k l → PT.coeffs λ d → trans (coeff-φX (p PS.+ₚ q) k l d) (trans (φ-cong (PS.coeff-+ p q d) k l)
          (trans (φ-+ _ _ k l) (trans (+-cong (sym (coeff-φX p k l d)) (sym (coeff-φX q k l d))) (sym (PT.coeff-+ (φX p k l) (φX q k l) d)))))
      ; φ-* = λ p q k l → PT.coeffs λ d → trans (coeff-φX (p PS.*ₚ q) k l d)
          (trans (product p q k l d) (sym (coeff-sum (λ s → φX p k s PT.*ₚ φX q s l) d)))
      ; φ-1 = λ k l → PT.coeffs λ where
          zero → trans (φ-1 k l) (sym (coeff-I k l))
          (suc d) → sym (coeff-I-suc k l d)
      }

    eval-φX : ∀ p k l → PT.eval (φX p k l) 1# ≈ φ (PS.eval p S.1#) k l
    eval-φX [] k l = sym (φ-0 k l)
    eval-φX (a ∷ p) k l = begin
      φ a k l + 1# * PT.eval (φX p k l) 1#
        ≈⟨ +-congˡ (trans (*-identityˡ _) (eval-φX p k l)) ⟩
      φ a k l + φ (PS.eval p S.1#) k l
        ≈⟨ φ-+ _ _ k l ⟨
      φ (a S.+ PS.eval p S.1#) k l
        ≈⟨ φ-cong (S.+-congˡ (S.sym (S.*-identityˡ _))) k l ⟩
      φ (a S.+ S.1# S.* PS.eval p S.1#) k l ∎

------------------------------------------------------------------------
-- The theorem.

det-blocks : ∀ {c ℓ} {n m : ℕ} {S T : CommutativeRing c ℓ} (ρ : Representation n S T)
  (N : Fin m → Fin m → CommutativeRing.Carrier S) →
  CommutativeRing._≈_ T (Matrix.Determinant.det T (Blocks.Φ ρ N)) (Blocks.δ ρ (Matrix.Determinant.det S N))
det-blocks {m = zero} {S = S} {T} ρ N =
  trans (trans (det-cong {M = Blocks.Φ ρ N} {N = I {zero}} (λ ())) (det-identity zero))
    (sym (trans (Blocks.δ-cong ρ (S.trans (Sᴰ.det-cong {M = N} {N = Sᴵ.I {zero}} (λ ())) (Sᴰ.det-identity zero))) (Blocks.δ-1 ρ)))
  where
  module S = CommutativeRing S
  module Sᴰ = Matrix.Determinant S
  module Sᴵ = Matrix.Base S.semiring
  open CommutativeRing T using (trans; sym; semiring)
  open Matrix.Base semiring using (I)
  open Matrix.Determinant T using (det-cong; det-identity)
det-blocks {n = n} {m = suc m} {S} {T} ρ N = begin
  det (Φ N)                                  ≈⟨ det-cong {M = Φ N} {N = λ x y → PT.eval (XB.Φ N′ x y) 1#} at-one ⟩
  det (λ x y → PT.eval (XB.Φ N′ x y) 1#)     ≈⟨ PT.det-eval (XB.Φ N′) 1# ⟨
  PT.eval (Xdet.det (XB.Φ N′)) 1#            ≈⟨ PT.eval-cong 1# generic ⟩
  PT.eval (XB.δ (Sdet.det N′)) 1#            ≈⟨ PT.det-eval (XB.φ (Sdet.det N′)) 1# ⟩
  det (λ k l → PT.eval (XB.φ (Sdet.det N′) k l) 1#)
    ≈⟨ det-cong {M = λ k l → PT.eval (XB.φ (Sdet.det N′) k l) 1#} {N = φ (PS.eval (Sdet.det N′) S.1#)} (E.eval-φX (Sdet.det N′)) ⟩
  δ (PS.eval (Sdet.det N′) S.1#)             ≈⟨ δ-cong (S.trans (PS.det-eval N′ S.1#) (Sᴰ.det-cong {M = λ i j → PS.eval (N′ i j) S.1#} {N = N} back)) ⟩
  δ (Sᴰ.det N) ∎
  where
  module S = CommutativeRing S
  module PS = Evaluation S
  module PT = Evaluation T
  module E = Extend ρ
  open CommutativeRing T hiding (zero)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Matrix.Determinant T using (det; det-cong; det-identity)
  module Sᴰ = Matrix.Determinant S
  module Sdet = Matrix.Determinant PS.polyRing
  module Xdet = Matrix.Determinant PT.polyRing
  open Blocks ρ
  module XB = Blocks E.extend

  -- The pivot b is replaced by 1 + X·(b − 1).
  N′ : Fin (suc m) → Fin (suc m) → PS.Poly
  N′ zero zero = S.1# ∷ (N zero zero S.+ S.- S.1#) ∷ []
  N′ zero (suc j) = PS.const (N zero (suc j))
  N′ (suc i) j = PS.const (N (suc i) j)

  back : ∀ i j → PS.eval (N′ i j) S.1# S.≈ N i j
  back zero zero = S.trans (S.+-congˡ (S.trans (S.*-identityˡ _) (S.trans (S.+-congˡ (S.zeroʳ _)) (S.+-identityʳ _))))
    (S.trans (S.+-comm _ _) (S.trans (S.+-assoc _ _ _) (S.trans (S.+-congˡ (S.-‿inverseˡ _)) (S.+-identityʳ _))))
  back zero (suc j) = PS.eval-const _ _
  back (suc i) j = PS.eval-const _ _

  at-one : ∀ x y → Φ N x y ≈ PT.eval (XB.Φ N′ x y) 1#
  at-one x y = sym (trans (E.eval-φX (N′ i j) k l)
    (φ-cong {PS.eval (N′ i j) S.1#} {N i j} (back i j) k l))
    where
    i = proj₁ (remQuot {suc m} n x)
    k = proj₂ (remQuot {suc m} n x)
    j = proj₁ (remQuot {suc m} n y)
    l = proj₂ (remQuot {suc m} n y)

  constant : PT.coeff (XB.δ (N′ zero zero)) 0 ≈ 1#
  constant = begin
    PT.coeff d 0                              ≈⟨ sym (trans (+-congˡ (zeroˡ _)) (+-identityʳ _)) ⟩
    PT.coeff d 0 + 0# * PT.eval (tail d) 0#   ≈⟨ eval-zero d ⟨
    PT.eval d 0#                              ≈⟨ PT.det-eval (XB.φ (N′ zero zero)) 0# ⟩
    det (λ k l → PT.eval (XB.φ (N′ zero zero) k l) 0#)
      ≈⟨ det-cong {M = λ k l → PT.eval (XB.φ (N′ zero zero) k l) 0#} {N = φ S.1#}
           (λ k l → trans (+-congˡ (zeroˡ _)) (+-identityʳ _)) ⟩
    δ S.1#                                    ≈⟨ δ-1 ⟩
    1# ∎
    where
    d = XB.δ (N′ zero zero)
    tail : PT.Poly → PT.Poly
    tail [] = []
    tail (_ ∷ p) = p
    eval-zero : ∀ p → PT.eval p 0# ≈ PT.coeff p 0 + 0# * PT.eval (tail p) 0#
    eval-zero [] = sym (trans (+-identityˡ _) (zeroˡ _))
    eval-zero (a ∷ p) = refl

  generic : CommutativeRing._≈_ PT.polyRing (Xdet.det (XB.Φ N′)) (XB.δ (Sdet.det N′))
  generic = XB.step {m} (λ F → det-blocks E.extend F) N′ (PT.regular (XB.δ (N′ zero zero)) constant)
