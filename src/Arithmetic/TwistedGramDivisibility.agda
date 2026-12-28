{-# OPTIONS --safe --without-K #-}
-- Size against divisibility for a Gram determinant, with one twist per prime (integer form).
--
-- Let A be a d × d integer matrix with det A ≠ 0 whose rows have squared norm at most B, and let
-- Gram X = (⟨Xᵢ, Xⱼ⟩) be the Gram matrix of the rows of X. For distinct primes q ∈ S choose a twist M_q,
-- an integer matrix whose determinant is prime to q (invertible over ℤ_q). Suppose
--   q^{e_q} ∣ det Gram (M_q · A)   for every q ∈ S.
-- Then
--   ∏_{q∈S} q^{e_q} ≤ B^d.                                           (`twisted-size-against-divisibility`)
--
-- Proof. det Gram X = (det X)² (`gram-det`: Gram X = X·Xᵀ, `det-mul`, `det-transpose`), so
-- det Gram (M_q A) = (det M_q)² (det A)². The twist is prime to q, hence q^{e_q} ∣ (det A)²
-- (`coprime-divisor`). The prime powers are coprime, so ∏ q^{e_q} ∣ (det A)² (`PrimeBudget.combine-listed`),
-- and (det A)² ≤ ∏ ‖Aᵢ‖² ≤ B^d (Hadamard). The twisted Gram determinants carry the local information; the
-- bound is on the untwisted lattice, as for the product formula in the source.
-- Source: grh-lean `New.TwistedLattice.covolume_add_index_nonneg`, `covolumeLe_of_normSqAt_le`
-- (New/Reduction/Lattices/TwistedLattice.lean), integer form over a finite set of primes; Bost (2001),
-- Laurent (1994). `Arithmetic.SizeVersusDivisibility` is the case of trivial twists with q^{e_q} ∣ det A.
module Arithmetic.TwistedGramDivisibility where

open import Data.Nat.Base as ℕ using (ℕ; _^_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Base using (NonZero; _≤_)
open import Data.Nat.Divisibility using (_∣_; ∣⇒≤; *-monoˡ-∣)
import Data.Nat.Coprimality as C
open C using (Coprime; coprime-divisor; 1-coprimeTo)
open import Data.Nat.Divisibility using (∣-trans)
open import Data.Product.Base using (_,_)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣; +≤+) renaming (_≤_ to _≤ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as Z
open import Data.List.Base using (List; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Vec.Base using (tabulate)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Arithmetic.IntegerRational using (ordered; square-nonneg)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-mul)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
import Matrix.Hadamard Z.+-*-commutativeRing ordered square-nonneg as HZ
open import Arithmetic.PrimeBudget using (base; Primes; budget; combine-listed)
open import Arithmetic.RankLiouville using (norms-rows)
open import Matrix.IntegerHadamard using (hadamard-ℤ)

Gram : ∀ {d} → Matrix d d → Matrix d d
Gram X i j = HZ.dot (X i) (X j)

gram-det : ∀ {d} (X : Matrix d d) → det (Gram X) ≡ det X *ᶻ det X
gram-det X = P.trans refl (P.trans (det-mul X (λ i j → X j i)) (P.cong (det X *ᶻ_) (det-transpose X)))

private
  coprime-* : ∀ {a b n} → Coprime a n → Coprime b n → Coprime (a * b) n
  coprime-* {a} {b} {n} ca cb (da , dn) = cb (coprime-divisor cd da , dn)
    where cd : Coprime _ a
          cd (g∣d , g∣a) = ca (g∣a , ∣-trans g∣d dn)

  coprime-^ : ∀ {q n} e → Coprime q n → Coprime (q ^ e) n
  coprime-^ ℕ.zero c = 1-coprimeTo _
  coprime-^ (ℕ.suc e) c = coprime-* c (coprime-^ e c)

  coprime-square : ∀ {m n} → Coprime m n → Coprime m (n * n)
  coprime-square c = C.sym (coprime-* (C.sym c) (C.sym c))

  nzsq : ∀ x → x ≢ + 0 → NonZero (∣ x ∣ * ∣ x ∣)
  nzsq (+ 0) ne = ⊥-elim (ne refl)
  nzsq (+ ℕ.suc k) _ = _
  nzsq ℤ.-[1+ k ] _ = _

  sq-abs : ∀ x → x *ᶻ x ≡ + ∣ x ∣ *ᶻ + ∣ x ∣
  sq-abs (+ n) = refl
  sq-abs ℤ.-[1+ n ] = refl

  rearrange : ∀ a b → (a * b) * (a * b) ≡ (a * a) * (b * b)
  rearrange a b = P.trans (NP.*-assoc a b (a * b))
    (P.trans (P.cong (a *_) (P.trans (P.sym (NP.*-assoc b a b)) (P.trans (P.cong (_* b) (NP.*-comm b a)) (NP.*-assoc a b b))))
      (P.sym (NP.*-assoc a a (b * b))))

  -- q^e ∣ det Gram (M·A) and q ∤ det M give q^e ∣ (det A)².
  abs-sq-prod : ∀ m a → ∣ (m *ᶻ a) *ᶻ (m *ᶻ a) ∣ ≡ (∣ m ∣ * ∣ m ∣) * (∣ a ∣ * ∣ a ∣)
  abs-sq-prod m a = P.trans (Z.∣i*j∣≡∣i∣*∣j∣ (m *ᶻ a) (m *ᶻ a))
    (P.trans (P.cong₂ _*_ (Z.∣i*j∣≡∣i∣*∣j∣ m a) (Z.∣i*j∣≡∣i∣*∣j∣ m a)) (rearrange ∣ m ∣ ∣ a ∣))

  -- q^e ∣ det Gram (M·A) and q ∤ det M give q^e ∣ (det A)².
  strip : ∀ q e (m a : ℤ) → Coprime (base q) ∣ m ∣ → base q ^ e ∣ ∣ (m *ᶻ a) *ᶻ (m *ᶻ a) ∣ → base q ^ e ∣ ∣ a ∣ * ∣ a ∣
  strip q e m a c h = coprime-divisor (coprime-square (coprime-^ e c)) (P.subst (base q ^ e ∣_) (abs-sq-prod m a) h)

  local : ∀ {d} (A M : Matrix d d) q e → Coprime (base q) ∣ det M ∣ → base q ^ e ∣ ∣ det (Gram (M · A)) ∣ →
    base q ^ e ∣ ∣ det A ∣ * ∣ det A ∣
  local A M q e c h = strip q e (det M) (det A) c
    (P.subst (λ t → base q ^ e ∣ ∣ t ∣) (P.trans (gram-det (M · A)) (P.cong₂ _*ᶻ_ (det-mul M A) (det-mul M A))) h)

  all-local : ∀ {d} (A : Matrix d d) (M : ℕ → Matrix d d) (e : ℕ → ℕ) (qs : List ℕ) →
    All (λ q → Coprime (base q) ∣ det (M q) ∣) qs → All (λ q → base q ^ e q ∣ ∣ det (Gram (M q · A)) ∣) qs →
    All (λ q → base q ^ e q ∣ ∣ det A ∣ * ∣ det A ∣) qs
  all-local A M e [] [] [] = []
  all-local A M e (q ∷ qs) (c ∷ cs) (h ∷ hs) = local A (M q) q (e q) c h ∷ all-local A M e qs cs hs

twisted-size-against-divisibility : ∀ {d} (A : Matrix d d) B qs e → det A ≢ + 0 → Primes qs → Unique qs →
  (M : ℕ → Matrix d d) → All (λ q → Coprime (base q) ∣ det (M q) ∣) qs →
  All (λ q → base q ^ e q ∣ ∣ det (Gram (M q · A)) ∣) qs → (∀ i → HZ.dot (A i) (A i) ≤ᶻ + B) →
  + budget e qs ≤ᶻ + (B ^ d)
twisted-size-against-divisibility {d} A B qs e nz ps us M cs hs rows =
  Z.≤-trans (+≤+ le)
  (Z.≤-trans (Z.≤-reflexive (Z.pos-* ∣ det A ∣ ∣ det A ∣))
  (Z.≤-trans (Z.≤-reflexive (P.sym (sq-abs (det A))))
  (Z.≤-trans (hadamard-ℤ A) (norms-rows A B rows))))
  where
  instance _ : NonZero (∣ det A ∣ * ∣ det A ∣)
           _ = nzsq (det A) nz
  le : budget e qs ≤ ∣ det A ∣ * ∣ det A ∣
  le = ∣⇒≤ (combine-listed e ps us (all-local A M e qs cs hs))
