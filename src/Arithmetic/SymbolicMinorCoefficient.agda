{-# OPTIONS --safe --without-K #-}
-- Coefficients of the minors of A diag(w_e x_e) Bᵗ in the free ring R[x₀,…,x_{k−1}] (PT-2).
--
-- Setting. R is a commutative ring, A, B : d × k matrices over R, w : Fin k → R, and
--     `AxBt A B w` = A diag(w_e x_e) Bᵗ     over  R[x₀,…,x_{k−1}] = `Polynomial.Multivariate.Multi R k`
-- (the entries of A, B, w are the constants embed a, the x_e are the variables `var e`). For rows I, columns J (words of
-- length j) and b ∈ {0,1}ᵏ, `sq k p b` is the coefficient of the squarefree monomial x^b in p (`Polynomial.SquarefreeCoefficient`).
-- With c_{I,J}(K) = w^K · minor_{I,K}A · minor_{J,K}B (`Arithmetic.SymbolicMinorContent.coef`) and x^K = ∏_b x_{K_b}:
--   `sq-minor`            sq(minor_{I,J}(A x B)) b = Σ_{K increasing} c_{I,J}(K) · sq(x^K) b   for every b;
--   `coefficient-at-supp` for K₀ increasing, the coefficient of x^{K₀} (monomial of the letters of K₀) in minor_{I,J} is c_{I,J}(K₀);
--   `coefficient-off-supp` if b is not the support of an increasing j-word then the coefficient of x^b in minor_{I,J} is 0;
--   `gcd-of-coefficients` if G is a Bézout gcd of the w^K g_A(K) g_B(K) (g_A, g_B Bézout gcds of the minors minor_{·,K}A,
--                         minor_{·,K}B), then G is a Bézout gcd of the coefficients of x^{K} in minor_{ρ r, σ s}(A x B) over
--                         all (K, r, s): the content of the symbolic minors (`Arithmetic.SymbolicMinorContent.content-of-coefficients`).
-- By `Arithmetic.SymbolicMinorContent.symbolic-minor` the minor is Σ_{K increasing} x^K c(K), a combination of squarefree
-- monomials, so no other monomial occurs. Together with `coefficient-at-supp/off-supp` the content of all coefficients of
-- the polynomial minor_{I,J} is therefore the gcd of the c_{I,J}(K), K increasing.
-- Source: Tomov, Arithmetic tensor geometry and algebraic topology (paired torsion content); weighted Cauchy–Binet as in
-- `Arithmetic.SymbolicMinorContent`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module Arithmetic.SymbolicMinorCoefficient {c ℓ} (R : CommutativeRing c ℓ) (k : ℕ) where

private module R = CommutativeRing R
open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Data.Nat.Base as ℕ
open import Data.Bool.Base using (Bool)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.Multivariate R using (Multi; embed; var; embed-hom)
private module P′ = CommutativeRing (Multi k)
import Polynomial.SquarefreeCoefficient R as SQ
open SQ using (sq; xK; supp; sq-cong; sq-0; sq-+; sq-const*; sq-monomial-self; sq-monomial-other)
import Matrix.Determinant as MD
import Matrix.Compound as MC
import Matrix.Compound.BaseChange as BC
open import Matrix.Base R.semiring using (Matrix; sum-cong-≋)
open import Matrix.Determinant.Sign R using (Increasing; increasing?)
import Matrix.Determinant.Sign (Multi k) as SignP
import Arithmetic.PairedContent as PC
import Arithmetic.SymbolicMinorContent as SMC
import Matrix.CauchyBinet as CB
import Arithmetic.AdditiveBox as AB
import Arithmetic.IncreasingWeight as IW
open import Arithmetic.IncreasingSupport R using (increasing-distinct; supp-injective)

private
  module DR = MD R
  module DP = MD (Multi k)
  module CR = MC R
  module CBR = CB R
  module CBP = CB (Multi k)
  module CP = MC (Multi k)
  module SR = SMC R
  module SP = SMC (Multi k)
  module PCP = PC (Multi k)
  module PCR = PC R
  module BCk = BC R (Multi k) (embed k) (embed-hom k)
  module H = IsRingHomomorphism (embed-hom k)
  module WR = IW R
  module WP = IW (Multi k)
  module ABP = AB (Multi k)
  module ABR = AB R
  variable d j : ℕ

------------------------------------------------------------------------
-- The polynomial matrix A diag(w x) Bᵗ

-- Constant matrices over R[x].
const-matrix : Matrix d k → Fin d → Fin k → CommutativeRing.Carrier (Multi k)
const-matrix A i l = embed k (A i l)

-- A diag(w_e x_e) Bᵗ over R[x₀,…,x_{k−1}].
AxBt : (A B : Matrix d k) (w : Fin k → R.Carrier) → Fin d → Fin d → CommutativeRing.Carrier (Multi k)
AxBt A B w = PCP.weighted (const-matrix A) (const-matrix B) (λ e → embed k (w e) P′.* var e)

------------------------------------------------------------------------
-- The coefficient c_{I,J}(K) is constant

private
  ∏-hom : ∀ {n} (g : Fin n → R.Carrier) → embed k (DR.∏ g) P′.≈ DP.∏ (λ i → embed k (g i))
  ∏-hom {ℕ.zero} g = H.1#-homo
  ∏-hom {ℕ.suc n} g = P′.trans (H.*-homo _ _) (P′.*-cong P′.refl (∏-hom (λ i → g (Fin.suc i))))

  coef-const : (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (K : Vec (Fin k) j) →
    SP.coef (const-matrix A) (const-matrix B) (λ e → embed k (w e)) I J K P′.≈ embed k (SR.coef A B w I J K)
  coef-const A B w I J K = P′.sym (P′.trans (H.*-homo _ _) (P′.*-cong (P′.trans (H.*-homo _ _) (P′.*-cong (BCk.minor-hom A I K) (∏-hom (λ b → w (lookup K b))))) (BCk.minor-hom B J K)))

  ∏-xK : ∀ {j} (K : Vec (Fin k) j) → DP.∏ (λ b → var (lookup K b)) P′.≈ xK K
  ∏-xK [] = P′.refl
  ∏-xK (a ∷ K) = P′.*-cong P′.refl (∏-xK K)

  -- Increasing is the same predicate over every ring.
  to-P : ∀ {j} ℓ (K : Vec (Fin k) j) → Increasing ℓ K → SignP.Increasing ℓ K
  to-P ℓ [] _ = _
  to-P ℓ (a ∷ K) (l , inc) = l , to-P _ K inc

  from-P : ∀ {j} ℓ (K : Vec (Fin k) j) → SignP.Increasing ℓ K → Increasing ℓ K
  from-P ℓ [] _ = _
  from-P ℓ (a ∷ K) (l , inc) = l , from-P _ K inc

  -- The weighted term of K, read at the monomial b.
  Term : (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (b : Vec Bool k) (K : Vec (Fin k) j) → Set ℓ
  Term A B w I J b K =
    sq k (CBP.increasing-weight K P′.* (DP.∏ (λ i → var (lookup K i)) P′.* SP.coef (const-matrix A) (const-matrix B) (λ e → embed k (w e)) I J K)) b
    R.≈ CBR.increasing-weight K R.* (SR.coef A B w I J K R.* sq k (xK K) b)

  term-yes : (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (b : Vec Bool k) (K : Vec (Fin k) j) → Increasing 0 K → Term A B w I J b K
  term-yes A B w I J b K inc = R.trans (sq-cong k (P′.trans (P′.*-cong (WP.weight-yes K (to-P 0 K inc)) P′.refl) (P′.trans (P′.*-identityˡ _)
      (P′.trans (P′.*-cong (∏-xK K) (coef-const A B w I J K)) (P′.*-comm _ _)))) b)
    (R.trans (sq-const* k (SR.coef A B w I J K) (xK K) b) (R.sym (R.trans (R.*-cong (WR.weight-yes K inc) R.refl) (R.*-identityˡ _))))

  term-no : (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (b : Vec Bool k) (K : Vec (Fin k) j) → ¬ Increasing 0 K → Term A B w I J b K
  term-no A B w I J b K ¬inc = R.trans (sq-cong k (P′.trans (P′.*-cong (WP.weight-no K (λ i → ¬inc (from-P 0 K i))) P′.refl) (P′.zeroˡ _)) b)
    (R.trans (sq-0 k b) (R.sym (R.trans (R.*-cong (WR.weight-no K ¬inc) R.refl) (R.zeroˡ _))))

  term : (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (b : Vec Bool k) (K : Vec (Fin k) j) → Term A B w I J b K
  term A B w I J b K = go (increasing? 0 K)
    where
    go : Dec (Increasing 0 K) → Term A B w I J b K
    go (yes inc) = term-yes A B w I J b K inc
    go (no ¬inc) = term-no A B w I J b K ¬inc

  module Ad (b : Vec Bool k) = ABP.Additive R (λ p → sq k p b) (sq-0 k b) (λ x y → sq-+ k x y b)

------------------------------------------------------------------------
-- Coefficients of the symbolic minor

-- Every squarefree coefficient of minor_{I,J}(A x B) is a sum over increasing words K of c_{I,J}(K) · (coefficient of x^b in x^K).
sq-minor : ∀ {d j} (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (b : Vec Bool k) →
  sq k (CP.minor (AxBt A B w) I J) b R.≈ CR.Σinc (λ K → SR.coef A B w I J K R.* sq k (xK K) b)
sq-minor {d} {j} A B w I J b = R.trans
  (sq-cong k (SP.symbolic-minor (const-matrix A) (const-matrix B) (λ e → embed k (w e)) var I J) b)
  (R.trans (Ad.box-add b (λ K → CBP.increasing-weight K P′.* (DP.∏ (λ i → var (lookup K i)) P′.*
                SP.coef (const-matrix A) (const-matrix B) (λ e → embed k (w e)) I J K)))
    (DR.box-cong {m = k} {d = j} (term A B w I J b)))

private
  -- A term vanishes if the monomial coefficient vanishes on increasing words.
  term-zero : ∀ {j} (c : Vec (Fin k) j → R.Carrier) (s : Vec (Fin k) j → R.Carrier) (K : Vec (Fin k) j) →
    (Increasing 0 K → s K R.≈ R.0#) → CBR.increasing-weight K R.* (c K R.* s K) R.≈ R.0#
  term-zero c s K h = go (increasing? 0 K)
    where
    go : Dec (Increasing 0 K) → CBR.increasing-weight K R.* (c K R.* s K) R.≈ R.0#
    go (yes inc) = R.trans (R.*-cong R.refl (R.trans (R.*-cong R.refl (h inc)) (R.zeroʳ _))) (R.zeroʳ _)
    go (no ¬inc) = R.trans (R.*-cong (WR.weight-no K ¬inc) R.refl) (R.zeroˡ _)

-- The coefficient of x^{K₀} (K₀ increasing) in minor_{I,J}(A x B) is c_{I,J}(K₀).
coefficient-at-supp : ∀ {d j} (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (K₀ : Vec (Fin k) j) → Increasing 0 K₀ →
  sq k (CP.minor (AxBt A B w) I J) (supp K₀) R.≈ SR.coef A B w I J K₀
coefficient-at-supp A B w I J K₀ inc₀ = R.trans (sq-minor A B w I J (supp K₀))
  (R.trans (ABR.box-single (λ K → CBR.increasing-weight K R.* (SR.coef A B w I J K R.* sq k (xK K) (supp K₀))) K₀ off)
    (R.trans (R.*-cong (WR.weight-yes K₀ inc₀) R.refl) (R.trans (R.*-identityˡ _)
      (R.trans (R.*-cong R.refl (sq-monomial-self K₀ (increasing-distinct K₀ inc₀))) (R.*-identityʳ _)))))
  where
  off : ∀ K → ¬ (K ≡ K₀) → CBR.increasing-weight K R.* (SR.coef A B w I J K R.* sq k (xK K) (supp K₀)) R.≈ R.0#
  off K ne = term-zero (SR.coef A B w I J) (λ K′ → sq k (xK K′) (supp K₀)) K
    (λ inc → sq-monomial-other K (supp K₀) (λ e → ne (supp-injective K K₀ inc inc₀ (P.sym e))))

-- A monomial x^b that is not the support of an increasing word has coefficient 0 in minor_{I,J}(A x B).
coefficient-off-supp : ∀ {d j} (A B : Matrix d k) (w : Fin k → R.Carrier) (I J : Vec (Fin d) j) (b : Vec Bool k) →
  (∀ K → Increasing 0 K → ¬ (b ≡ supp K)) → sq k (CP.minor (AxBt A B w) I J) b R.≈ R.0#
coefficient-off-supp {d} {j} A B w I J b h = R.trans (sq-minor A B w I J b)
  (R.trans (DR.box-cong {m = k} {d = j} {G = λ _ → R.0#}
             (λ K → term-zero (SR.coef A B w I J) (λ K′ → sq k (xK K′) b) K (λ inc → sq-monomial-other K b (h K inc))))
    (DR.box-const-zero {m = k} {d = j}))

------------------------------------------------------------------------
-- Content of the coefficients

private
  bezout₃-cong : ∀ {m p q g} {a a′ : Fin m → Fin p → Fin q → R.Carrier} → (∀ K r s → a K r s R.≈ a′ K r s) →
    SR.BezoutGcd₃ g a → SR.BezoutGcd₃ g a′
  bezout₃-cong e B = record
    { divides = λ K r s → let (u , eu) = SR.BezoutGcd₃.divides B K r s in u , R.trans eu (e K r s)
    ; coeff = SR.BezoutGcd₃.coeff B
    ; combo = R.trans (SR.BezoutGcd₃.combo B)
        (sum-cong-≋ (λ K → sum-cong-≋ (λ r → sum-cong-≋ (λ s → R.*-cong R.refl (e K r s)))))
    }

-- The content of the symbolic minors: G is a Bézout gcd of the coefficients of x^{κ m} in all minors minor_{ρ r, σ s}(A x B).
gcd-of-coefficients : ∀ {d j m p q G} {gA gB : Fin m → R.Carrier} (A B : Matrix d k) (w : Fin k → R.Carrier)
  (ρ : Fin p → Vec (Fin d) j) (σ : Fin q → Vec (Fin d) j) (κ : Fin m → Vec (Fin k) j) → (∀ K → Increasing 0 (κ K)) →
  (∀ K → PCR.BezoutGcd (gA K) (λ r → CR.minor A (ρ r) (κ K))) → (∀ K → PCR.BezoutGcd (gB K) (λ s → CR.minor B (σ s) (κ K))) →
  PCR.BezoutGcd G (λ K → DR.∏ (λ b → w (lookup (κ K) b)) R.* (gA K R.* gB K)) →
  SR.BezoutGcd₃ G (λ K r s → sq k (CP.minor (AxBt A B w) (ρ r) (σ s)) (supp (κ K)))
gcd-of-coefficients A B w ρ σ κ inc GA GB Γ = bezout₃-cong
  (λ K r s → R.sym (coefficient-at-supp A B w (ρ r) (σ s) (κ K) (inc K)))
  (SR.content-of-coefficients A B w ρ σ κ GA GB Γ)
