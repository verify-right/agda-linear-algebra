{-# OPTIONS --safe --without-K #-}
-- Rank defect certificates.
--
-- `Defect r A B` is a factorisation of the difference through r columns:
--     A − B = X · Y,   X : m × r,  Y : r × n,
-- over a commutative ring, with no field, decidability or rank function.
-- It is the constructive form of `LowRank.factor` ("rank ≤ r iff A factors
-- through Fin r") applied to A − B.  Over a field, `Defect r A B` implies
-- rank (A − B) ≤ r by `LinearAlgebra.RankSum.rank-through`; this bridge is not
-- proved here.
--
-- Laws (budgets are natural numbers; relative budgets are cross-multiplied):
--   defect-refl    Defect 0 A A
--   defect-symm    Defect r A B → Defect r B A
--   defect-trans   Defect r A B → Defect s B C → Defect (r + s) A C
--   defect-weaken  Defect r A B → Defect (r + t) A B
--   defect-mono    r ≤ s → Defect r A B → Defect s A B
--   rel-trans      relative budgets p/q on width n add: p/q + p'/q'
--
-- Source (statements ported; proofs are certificate-based and constructive):
--   `RankErr.mono`, `RankErr.symm`, `RankErr.trans` in
--   openai_math/lean/OAI/NumberTheory/Transcendence/MatrixApprox/RankErr.lean.
-- There `RankErr e A B` is `rank (A − B) ≤ e · card n` with real e; the
-- relative form here is `RelDefect`.  The certificates need only a commutative
-- ring.
open import Algebra.Bundles using (CommutativeRing; Ring)

module Matrix.RankDefect.Core {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; _-_; -_; 0#; semiring; ring; setoid; refl; sym; trans;
  +-cong; +-assoc; +-identityˡ; -‿inverseˡ; +-identityʳ; -‿cong; -‿inverseʳ; zeroʳ; *-cong)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _≋_; ≋-refl; ≋-sym; ≋-trans; _·_; ·-cong; ·-zeroʳ)
open import Matrix.BlockCat semiring using (hcat; vcat; hcat-vcat)
open import Matrix.Ring ring using (sum-neg)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid R) using (∑-distrib-+)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as NP
import Data.Nat.Solver as NS
module NSol = NS.+-*-Solver
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Level using (_⊔_)
import Relation.Binary.PropositionalEquality as ≡

------------------------------------------------------------------------
-- Entrywise difference and the certificate

infixl 6 _⊟_
_⊟_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(A ⊟ B) i j = A i j - B i j

Zero : ∀ {m n} → Matrix m n
Zero _ _ = 0#

Defect : ∀ {m n} → ℕ → Matrix m n → Matrix m n → Set (c ⊔ ℓ)
Defect {m} {n} r A B = Σ (Matrix m r) λ X → Σ (Matrix r n) λ Y → (A ⊟ B) ≋ (X · Y)

-- A relative budget p/q on width n: some r with q·r ≤ p·n.
RelDefect : ∀ {m n} → ℕ → ℕ → Matrix m n → Matrix m n → Set (c ⊔ ℓ)
RelDefect {m} {n} p q A B = Σ ℕ λ r → (q ℕ.* r ≤ p ℕ.* n) × Defect r A B

------------------------------------------------------------------------
-- Sums of differences

sum-sub : ∀ {k} (f g : Fin k → Carrier) → sum (λ l → f l - g l) ≈ sum f - sum g
sum-sub {k} f g = trans (∑-distrib-+ f (λ l → - g l)) (+-cong refl (sum-neg g))

------------------------------------------------------------------------
-- Laws

defect-refl : ∀ {m n} (A : Matrix m n) → Defect 0 A A
defect-refl A = (λ _ ()) , (λ ()) , (λ i j → -‿inverseʳ (A i j))

defect-weaken : ∀ {m n r} t {A B : Matrix m n} → Defect r A B → Defect (r ℕ.+ t) A B
defect-weaken {m} {n} {r} t {A} {B} (X , Y , e) =
  hcat X (Zero {m} {t}) , vcat Y (Zero {t} {n}) , λ i j →
    trans (e i j)
      (trans (sym (+-identityʳ _))
        (trans (+-cong refl (sym (·-zeroʳ {m} {t} {n} (Zero {m} {t}) i j)))
               (sym (hcat-vcat X (Zero {m} {t}) Y (Zero {t} {n}) i j))))

defect-mono : ∀ {m n r s} {A B : Matrix m n} → r ≤ s → Defect r A B → Defect s A B
defect-mono {r = r} {s} r≤s d =
  ≡.subst (λ k → Defect k _ _) (NP.m+[n∸m]≡n r≤s) (defect-weaken (s ℕ.∸ r) d)

defect-symm : ∀ {m n r} {A B : Matrix m n} → Defect r A B → Defect r B A
defect-symm {r = r} {A} {B} (X , Y , e) =
  (λ i l → - X i l) , Y , λ i j →
    trans (sym (trans (⁻¹-anti-homo-∙ (A i j) (- B i j)) (+-cong (⁻¹-involutive (B i j)) refl)))
      (trans (-‿cong (e i j))
        (sym (trans (sum-cong-≋ {r} (λ l → sym (neg-mul (X i l) (Y l j)))) (sum-neg (λ l → X i l * Y l j)))))
  where
  open import Algebra.Properties.Group (Ring.+-group ring) using (⁻¹-anti-homo-∙; ⁻¹-involutive)
  neg-mul : ∀ x y → - (x * y) ≈ (- x) * y
  neg-mul = -‿distribˡ-*
    where open import Algebra.Properties.Ring ring using (-‿distribˡ-*)

-- (a − b) + (b − c) = a − c
sub-chain : ∀ a b c → (a - b) + (b - c) ≈ a - c
sub-chain a b c = trans (+-assoc a (- b) (b + - c))
  (+-cong refl (trans (sym (+-assoc (- b) b (- c))) (trans (+-cong (-‿inverseˡ b) refl) (+-identityˡ (- c)))))

defect-trans : ∀ {m n r s} {A B C : Matrix m n} → Defect r A B → Defect s B C → Defect (r ℕ.+ s) A C
defect-trans {A = A} {B} {C} (X , Y , e) (X′ , Y′ , e′) =
  hcat X X′ , vcat Y Y′ , λ i j →
    trans (sym (sub-chain (A i j) (B i j) (C i j)))
      (trans (+-cong (e i j) (e′ i j)) (sym (hcat-vcat X X′ Y Y′ i j)))

------------------------------------------------------------------------
-- Relative budgets: p/q + p′/q′ = (p q′ + p′ q)/(q q′)

rel-trans : ∀ {m n p q p′ q′} {A B C : Matrix m n} → RelDefect p q A B → RelDefect p′ q′ B C
          → RelDefect (p ℕ.* q′ ℕ.+ p′ ℕ.* q) (q ℕ.* q′) A C
rel-trans {n = n} {p} {q} {p′} {q′} (r , br , d) (s , bs , d′) =
  r ℕ.+ s , bound , defect-trans d d′
  where
  bound : (q ℕ.* q′) ℕ.* (r ℕ.+ s) ≤ (p ℕ.* q′ ℕ.+ p′ ℕ.* q) ℕ.* n
  bound = NP.≤-trans
    (NP.≤-reflexive (NSol.solve 4 (λ q q′ r s → (q NSol.:* q′) NSol.:* (r NSol.:+ s)
                       NSol.:= (q NSol.:* r) NSol.:* q′ NSol.:+ q NSol.:* (q′ NSol.:* s)) ≡.refl q q′ r s))
    (NP.≤-trans (NP.+-mono-≤ (NP.*-monoˡ-≤ q′ br) (NP.*-monoʳ-≤ q bs))
      (NP.≤-reflexive (NSol.solve 5 (λ p q q′ p′ n → (p NSol.:* n) NSol.:* q′ NSol.:+ q NSol.:* (p′ NSol.:* n)
                       NSol.:= (p NSol.:* q′ NSol.:+ p′ NSol.:* q) NSol.:* n) ≡.refl p q q′ p′ n)))
