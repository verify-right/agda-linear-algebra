{-# OPTIONS --safe --without-K #-}
-- Smith normal form over an effective Euclidean domain.
--
-- Input: a commutative ring R with
--   * a Euclidean structure (`Algebra.EuclideanDomain.Euclidean`): a measure
--     ν, decidable equality to 0, and division with remainder;
--   * `strict`: if b divides a ≠ 0 and a does not divide b, then ν b < ν a;
--   * `ν-mul`: ν a ≤ ν (a·b) for a, b ≠ 0.
-- `smith A` returns D with U·A·V = D for invertible U, V (`Equivalent`), and
-- a proof that D is diagonal with each entry dividing the next (`Smith`).
-- Termination: each Bézout step replaces the pivot by a gcd that is a proper
-- divisor of it, so ν of the pivot strictly decreases; the recursion runs on
-- that measure as fuel.
--
-- Difference from `Integer.Smith`: over a general Euclidean domain there is no
-- canonical choice among associates, so the pivots are only nonzero, not
-- normalized. The integer version returns positive pivots.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, Theorem 4.2
--   (elementary divisors over a principal ring);
--   H. J. S. Smith (1861), On systems of linear indeterminate equations and
--   congruences, Phil. Trans. R. Soc. 151, 293–326.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; _<_; _≤_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.EuclideanSmith {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open Algebra.EuclideanDomain.Euclidean E
open Algebra.EuclideanMeasure R E using (Measure)
open Measure M
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (zero; suc; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (any?)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Matrix.Base semiring
open import Matrix.Block R using (rows; cols; scale-rows)
open import Matrix.Equivalence R
open import Matrix.Corner R
open import Matrix.RingOperations R using (gcd-pair; gcd-top; gcd-bottom; add-pair; swap-pair)
open import Algebra.CoprimePower R using (GCD)
open import Algebra.EuclideanDomain R using (gcd-cert)
open import Algebra.SmithShape R public

-- Divisibility is decidable: divide and test the remainder.
div? : ∀ a b → ¬ (a ≈ 0#) → Dec (a ∥ b)
div? a b a≢0 = on-div (divmod b a a≢0)
  where
  on-div : Σ Carrier (λ q → Σ Carrier (λ r → (b ≈ a * q + r) × ((r ≈ 0#) ⊎ (ν r < ν a)))) → Dec (a ∥ b)
  on-div (q , r , b≈ , inj₁ r≈0) = yes (q , exact r≈0)
    where
    exact : r ≈ 0# → b ≈ a * q
    exact e = trans b≈ (trans (+-congˡ e) (+-identityʳ _))
  on-div (q , r , b≈ , inj₂ νr<νa) = on-zero (zero? r)
    where
    on-zero : Dec (r ≈ 0#) → Dec (a ∥ b)
    on-zero (yes r≈0) = yes (q , trans b≈ (trans (+-congˡ r≈0) (+-identityʳ _)))
    on-zero (no r≢0) = no not-div
      where
      -- If a divided b then r = b − a·q = a·(y − q) would be a nonzero multiple
      -- of a with ν r < ν a, contradicting ν-mul.
      not-div : ¬ (a ∥ b)
      not-div (y , b≈ay) = NP.<-irrefl P.refl (NP.<-≤-trans νr<νa bound)
        where
        x = y + - q
        r≈ax : r ≈ a * x
        r≈ax = begin
          r                       ≈⟨ solve 3 (λ u v w → w := (w :+ v :* u) :+ (:- (v :* u))) refl q a r ⟩
          (r + a * q) + - (a * q) ≈⟨ +-congʳ (trans (+-comm r (a * q)) (sym b≈)) ⟩
          b + - (a * q)           ≈⟨ +-congʳ b≈ay ⟩
          a * y + - (a * q)       ≈⟨ solve 3 (λ p u v → p :* u :+ (:- (p :* v)) := p :* (u :+ (:- v))) refl a y q ⟩
          a * x                   ∎
        x≢0 : ¬ (x ≈ 0#)
        x≢0 e = r≢0 (trans r≈ax (trans (*-congˡ e) (zeroʳ a)))
        bound : ν a ≤ ν r
        bound = NP.≤-trans (ν-mul a x a≢0 x≢0) (NP.≤-reflexive (P.sym (ν-cong r≈ax)))

private
  -- The gcd of a ≠ 0 and b is a proper divisor of a when a ∤ b, so its
  -- measure is smaller; and it is nonzero.
  gcd-divides-a : ∀ {a b} (G : GCD a b) → GCD.g G ∥ a
  gcd-divides-a G = GCD.a₁ G , GCD.a≈ G

  gcd-divides-b : ∀ {a b} (G : GCD a b) → GCD.g G ∥ b
  gcd-divides-b G = GCD.b₁ G , GCD.b≈ G

  gcd-smaller : ∀ {a b} (G : GCD a b) → ¬ (a ≈ 0#) → ¬ (a ∥ b) → ν (GCD.g G) < ν a
  gcd-smaller G a≢0 nd = strict a≢0 (gcd-divides-a G) (λ a∥g → nd (∥-trans a∥g (gcd-divides-b G)))

  gcd-nonzero : ∀ {a b} (G : GCD a b) → ¬ (a ≈ 0#) → ¬ (GCD.g G ≈ 0#)
  gcd-nonzero {a} G a≢0 e = a≢0 (trans (GCD.a≈ G) (trans (*-congʳ e) (zeroˡ (GCD.a₁ G))))

  bound-step : ∀ {g a f} → g < a → a < ℕ.suc f → g < f
  bound-step g<a a<sf = NP.<-≤-trans g<a (ℕ.s≤s⁻¹ a<sf)

  all-div : ∀ {k} p (f : Fin k → Carrier) → ¬ (p ≈ 0#) →
    ¬ (∃ λ i → ¬ (p ∥ f i)) → ∀ i → p ∥ f i
  all-div p f nz none i = on-div (div? p (f i) nz)
    where
    on-div : Dec (p ∥ f i) → p ∥ f i
    on-div (yes d) = d
    on-div (no nd) = ⊥-elim (none (i , nd))

  all-div₂ : ∀ {m n} p (f : Fin m → Fin n → Carrier) → ¬ (p ≈ 0#) →
    ¬ (∃ λ i → ∃ λ j → ¬ (p ∥ f i j)) → ∀ i j → p ∥ f i j
  all-div₂ p f nz none i = all-div p (f i) nz (λ { (j , nd) → none (i , j , nd) })

-- One pass: clear the first column and row, then check the interior.
loop : ∀ {m n} fuel (B : Matrix (ℕ.suc m) (ℕ.suc n)) → ν (B Fin.zero Fin.zero) < fuel →
  ¬ (B Fin.zero Fin.zero ≈ 0#) → Reduced B
loop ℕ.zero B () nz
loop (ℕ.suc f) B bound nz = on-column (any? (λ i → ¬? (div? (B Fin.zero Fin.zero) (B (Fin.suc i) Fin.zero) nz)))
  where
  on-column : Dec (∃ λ i → ¬ (B Fin.zero Fin.zero ∥ B (Fin.suc i) Fin.zero)) → Reduced B
  on-column (yes (i , bad)) = reduced-trans (eq-row-step op refl-equivalent) (loop f B′ bound′ nz′)
    where
    G = gcd-cert E (B Fin.zero Fin.zero) (B (Fin.suc i) Fin.zero)
    op = block-row (gcd-pair G) {Fin.zero} {Fin.suc i} (λ ())
    B′ = rows (Pair.forward (gcd-pair G)) Fin.zero (Fin.suc i) B
    top : B′ Fin.zero Fin.zero ≈ GCD.g G
    top = gcd-top G
    bound′ : ν (B′ Fin.zero Fin.zero) < f
    bound′ = NP.≤-<-trans (NP.≤-reflexive (ν-cong top)) (bound-step (gcd-smaller G nz bad) bound)
    nz′ : ¬ (B′ Fin.zero Fin.zero ≈ 0#)
    nz′ e = gcd-nonzero G nz (trans (sym top) e)
  on-column (no col-ok) = on-row (any? (λ j → ¬? (div? (B Fin.zero Fin.zero) (B Fin.zero (Fin.suc j)) nz)))
    where
    on-row : Dec (∃ λ j → ¬ (B Fin.zero Fin.zero ∥ B Fin.zero (Fin.suc j))) → Reduced B
    on-row (yes (j , bad)) = reduced-trans (eq-col-step op refl-equivalent) (loop f B′ bound′ nz′)
      where
      G = gcd-cert E (B Fin.zero Fin.zero) (B Fin.zero (Fin.suc j))
      op = block-col (gcd-pair G) {Fin.zero} {Fin.suc j} (λ ())
      B′ = cols (Pair.forward (gcd-pair G)) Fin.zero (Fin.suc j) B
      top : B′ Fin.zero Fin.zero ≈ GCD.g G
      top = gcd-top G
      bound′ : ν (B′ Fin.zero Fin.zero) < f
      bound′ = NP.≤-<-trans (NP.≤-reflexive (ν-cong top)) (bound-step (gcd-smaller G nz bad) bound)
      nz′ : ¬ (B′ Fin.zero Fin.zero ≈ 0#)
      nz′ e = gcd-nonzero G nz (trans (sym top) e)
    on-row (no row-ok) = on-interior (any? (λ i → any? (λ j → ¬? (div? p (rest₀ i j) nz))))
      where
      p = B Fin.zero Fin.zero
      col-div = all-div p (λ i → B (Fin.suc i) Fin.zero) nz col-ok
      row-div = all-div p (λ j → B Fin.zero (Fin.suc j)) nz row-ok
      S₁ = sweep-rows (λ i → - proj₁ (col-div i)) B
      S₂ = sweep-cols (λ j → - proj₁ (row-div j)) S₁
      to-S₂ : Equivalent B S₂
      to-S₂ = eq-col-step (sweep-col _) (eq-row-step (sweep-row _) refl-equivalent)
      rest₀ : Matrix _ _
      rest₀ i j = S₂ (Fin.suc i) (Fin.suc j)
      shape₀ : S₂ ≋ corner p rest₀
      shape₀ Fin.zero Fin.zero = refl
      shape₀ Fin.zero (Fin.suc j) = vanish _ p (row-div j)
      shape₀ (Fin.suc i) Fin.zero = vanish _ p (col-div i)
      shape₀ (Fin.suc i) (Fin.suc j) = refl
      on-interior : Dec (∃ λ i → ∃ λ j → ¬ (p ∥ rest₀ i j)) → Reduced B
      on-interior (no ok) = record
        { C = S₂ ; to-C = to-S₂ ; g = p ; g≢0 = nz ; rest = rest₀
        ; shape = shape₀ ; divides-rest = all-div₂ p rest₀ nz ok }
      on-interior (yes (i , j , bad)) = reduced-trans (eq-col-step op′ (eq-row-step op to-S₂)) (loop f T′ bound′ nz′)
        where
        op = block-row add-pair {Fin.zero} {Fin.suc i} (λ ())
        T = rows (Pair.forward add-pair) Fin.zero (Fin.suc i) S₂
        T₀₀ : T Fin.zero Fin.zero ≈ p
        T₀₀ = trans (add-entries (S₂ Fin.zero Fin.zero) (S₂ (Fin.suc i) Fin.zero))
          (trans (+-congˡ (shape₀ (Fin.suc i) Fin.zero)) (+-identityʳ p))
        T₀ⱼ : T Fin.zero (Fin.suc j) ≈ rest₀ i j
        T₀ⱼ = trans (add-entries (S₂ Fin.zero (Fin.suc j)) (S₂ (Fin.suc i) (Fin.suc j)))
          (trans (+-congʳ (shape₀ Fin.zero (Fin.suc j))) (+-identityˡ _))
        G = gcd-cert E (T Fin.zero Fin.zero) (T Fin.zero (Fin.suc j))
        op′ = block-col (gcd-pair G) {Fin.zero} {Fin.suc j} (λ ())
        T′ = cols (Pair.forward (gcd-pair G)) Fin.zero (Fin.suc j) T
        top : T′ Fin.zero Fin.zero ≈ GCD.g G
        top = gcd-top G
        nzT : ¬ (T Fin.zero Fin.zero ≈ 0#)
        nzT e = nz (trans (sym T₀₀) e)
        badT : ¬ (T Fin.zero Fin.zero ∥ T Fin.zero (Fin.suc j))
        badT d = bad (∥-cong T₀ⱼ (∥-mono T₀₀ d))
        bound′ : ν (T′ Fin.zero Fin.zero) < f
        bound′ = NP.≤-<-trans (NP.≤-reflexive (ν-cong top))
          (bound-step (NP.<-≤-trans (gcd-smaller G nzT badT) (NP.≤-reflexive (ν-cong T₀₀))) bound)
        nz′ : ¬ (T′ Fin.zero Fin.zero ≈ 0#)
        nz′ e = gcd-nonzero G nzT (trans (sym top) e)

------------------------------------------------------------------------
-- The algorithm.

smith : ∀ {m n} (A : Matrix m n) → Result A
smith {ℕ.zero} A = record { D = A ; equivalent = refl-equivalent ; normal = no-rows A }
smith {ℕ.suc m} {ℕ.zero} A = record { D = A ; equivalent = refl-equivalent ; normal = no-cols A }
smith {ℕ.suc m} {ℕ.suc n} A = on-entry (any? (λ i → any? (λ j → ¬? (zero? (A i j)))))
  where
  on-entry : Dec (∃ λ i → ∃ λ j → ¬ (A i j ≈ 0#)) → Result A
  on-entry (no none) = record { D = A ; equivalent = refl-equivalent ; normal = zeros A all-zero }
    where
    all-zero : A ≋ O
    all-zero i j = on-zero (zero? (A i j))
      where
      on-zero : Dec (A i j ≈ 0#) → A i j ≈ 0#
      on-zero (yes e) = e
      on-zero (no ne) = ⊥-elim (none (i , j , ne))
  on-entry (yes (i , j , nz)) = record
    { D = corner (g Rd) (D sub)
    ; equivalent = eq-trans (to-moved F)
        (eq-trans (equivalent-≋ (to-C Rd) (shape Rd)) (corner-equivalent (g Rd) (equivalent sub)))
    ; normal = pivot (g Rd) (D sub) (g≢0 Rd) ≋-refl divides-D (normal sub)
    }
    where
    F = front A i j
    nz-moved : ¬ (moved F Fin.zero Fin.zero ≈ 0#)
    nz-moved e = nz (trans (sym (corner-entry F)) e)
    Rd = loop (ℕ.suc (ν (moved F Fin.zero Fin.zero))) (moved F) (NP.n<1+n _) nz-moved
    sub = smith (rest Rd)
    divides-D : ∀ i j → g Rd ∥ D sub i j
    divides-D i j = ∥-cong (certificate (equivalent sub) i j)
      (∥-sandwich _ (left-factor (equivalent sub)) (rest Rd) (right-factor (equivalent sub)) (divides-rest Rd) i j)

