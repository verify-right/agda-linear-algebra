{-# OPTIONS --safe --without-K #-}
-- The Euler characteristic of homology lengths is the valuation of the torsion of the complex.
--
-- Let X be a complex of based free modules, X₀ = X_{N+1} = 0, whose homology has finite length, that is, X is exact over
-- the fraction field. Choose rows Sᵢ in Xᵢ₊₁ such that the rows of Sᵢ₊₁·d (i+1) together with Sᵢ form a basis of Xᵢ₊₁
-- over the fraction field: the square matrix Δᵢ = [Sᵢ₊₁·d (i+1) ; Sᵢ] has det Δᵢ ≠ 0 (`TorsionBasis`). The torsion of X
-- is τ = ∏ det Δᵢ^(±1), with alternating signs. `determinants` proves
--   χ X N = v(det Δ₀) − v(det Δ₁) + … ± v(det Δ_{N−1}) = v(τ).
-- The left side does not depend on S, so neither does v(τ). `Algebra.TorsionBasisExistence`
-- constructs S for a bounded complex whose homology has finite length.
--
-- Proof. Let eᵢ be the length of row (d i)/row (Sᵢ·d i). In each degree v(det Δᵢ) = ℓ(Hᵢ) + (eᵢ₊₁ + eᵢ), because
--   ℓ(Δᵢ) = ℓ(ker d i/row (Sᵢ₊₁·d (i+1))) + eᵢ   and   ℓ(ker d i/row (Sᵢ₊₁·d (i+1))) = ℓ(Hᵢ) + eᵢ₊₁.
-- The eᵢ cancel in the alternating sum.
-- Reference: J. Milnor, Whitehead torsion, Bull. Amer. Math. Soc. 72 (1966), 358–426, §3,
--   https://doi.org/10.1090/S0002-9904-1966-11484-2 (definition of the torsion of a based complex).
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Freyd.Kernel
import Algebra.UniformizerValuation
module Algebra.TorsionDeterminantLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (wk : Freyd.Kernel.WeakKernel R)
  (U : Algebra.UniformizerValuation.Uniformizer R)
  where

open CommutativeRing R using (semiring; _≈_; 0#; 1#; trans; sym; refl; +-assoc; +-congˡ; +-identityʳ; -‿inverseˡ)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (_↑ʳ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (vcat; vcat-·; hcat; hcat-right; hcat-↑ʳ)
open import Matrix.Determinant R using (det)
open import Matrix.RowSpanOrder R
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ⊞-comm; ·-distribʳ-⊞)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.Kernel R using (colL; colR; split-product; hcat-product; colR-hcat)
open import Freyd.RelativeImage R using (Through; module Relative)
open Freyd.Kernel.WeakKernel wk using (ker-zero; ker-fact)
import Algebra.EuclideanSmith R E M as S
open import Algebra.TorsionLength R E M using (1≉0; square-length)
open import Algebra.UniformizerValuation R using (valuation)
open Algebra.UniformizerValuation.Uniformizer U using (integral)
open import Algebra.HomologyLength R E M wk U
open import Algebra.EulerLength R E M wk U
open Complex

------------------------------------------------------------------------
-- Square matrices whose number of rows is only propositionally the number of columns

-- The determinant of an m × n matrix with m = n.
det-of : ∀ {m n} → m P.≡ n → Matrix m n → CommutativeRing.Carrier R
det-of P.refl A = det A

private
  module _ {m n : ℕ} where
    det-length : (e : m P.≡ n) (A : Matrix m n) (nz : ¬ (det-of e A ≈ 0#)) → length A P.≡ valuation U (det-of e A) nz
    det-length P.refl A nz = square-length U (S.smith A)
      record { matrix = A ; nonsingular = nz ; to = through-refl ; from = through-refl }

    det-kills : (e : m P.≡ n) (A : Matrix m n) → Through A (scalar (det-of e A))
    det-kills P.refl A = adjugate-through A

    independent : (e : m P.≡ n) (A : Matrix m n) → ¬ (det-of e A ≈ 0#) → ∀ {q} (V : Matrix q m) → V · A ≋ O → V ≋ O
    independent P.refl A nz V z = Cancellation.cancel-right integral A I I (·-identityˡ I) nz
      (≋-trans (·-cong {A = V} ≋-refl (·-identityʳ A)) (≋-trans z (≋-sym (zero-· (A · I)))))

------------------------------------------------------------------------
-- One degree

-- The length of row d/row (S·d).
index : ∀ {k a a₋} (S : Matrix k a) (d : Matrix a a₋) → ℕ
index S d = length (relations (S · d) d)

-- V·[S₊·d₊ ; S]·d = V₂·S·d, where V = [V₁ V₂].
boundary : ∀ {k₊ k a₊ a a₋} (S₊ : Matrix k₊ a₊) (S : Matrix k a) (d₊ : Matrix a₊ a) (d : Matrix a a₋) → d₊ · d ≋ O →
  ∀ {q} (V : Matrix q (k₊ ℕ.+ k)) → (V · vcat (S₊ · d₊) S) · d ≋ colR {p = k₊} {k} V · (S · d)
boundary {k₊} {k} S₊ S d₊ d dd V = ≋-trans (·-cong {B = d} (split-product V B S) ≋-refl)
  (≋-trans (·-distribʳ-⊞ (V₁ · B) (V₂ · S) d) (≋-trans (⊞-cong
    (≋-trans (·-assoc V₁ B d) (≋-trans (·-cong {A = V₁} ≋-refl B-d) (·-zeroʳ V₁)))
    (·-assoc V₂ S d)) (λ i j → CommutativeRing.+-identityˡ R _)))
  where
  B = S₊ · d₊
  V₁ = colL {p = k₊} {k} V
  V₂ = colR {p = k₊} {k} V
  B-d : B · d ≋ O
  B-d = ≋-trans (·-assoc S₊ d₊ d) (≋-trans (·-cong {A = S₊} ≋-refl dd) (·-zeroʳ S₊))

module _ {k₊ k a₊ a a₋ : ℕ} (S₊ : Matrix k₊ a₊) (S : Matrix k a) (d₊ : Matrix a₊ a) (d : Matrix a a₋)
  (dd : d₊ · d ≋ O) (size : k₊ ℕ.+ k P.≡ a) (nz : ¬ (det-of size (vcat (S₊ · d₊) S) ≈ 0#)) where

  private
    B = S₊ · d₊
    Δ = vcat B S
    K = kernel d
    δ = det-of size Δ
    top : Through Δ B
    top = through-top {A = Δ} {B} {S} through-refl
    bottom : Through Δ S
    bottom = through-bottom {A = Δ} {B} {S} through-refl
    B-d : B · d ≋ O
    B-d = ≋-trans (·-assoc S₊ d₊ d) (≋-trans (·-cong {A = S₊} ≋-refl dd) (·-zeroʳ S₊))
    B-in : Through K B
    B-in = ker-fact d B B-d

    Δ-d : ∀ {q} (V : Matrix q (k₊ ℕ.+ k)) → (V · Δ) · d ≋ colR {p = k₊} {k} V · (S · d)
    Δ-d = boundary S₊ S d₊ d dd

  -- det Δ carries row d into row (S·d).
  index-torsion : Torsion (S · d) d
  index-torsion = δ , nz , through-cong {A = S · d} {(proj₁ t · Δ) · d} {scalar δ · d}
    (·-cong {B = d} (proj₂ t) ≋-refl) (colR {p = k₊} {k} (proj₁ t) , ≋-sym (Δ-d (proj₁ t)))
    where t = det-kills size Δ

  module _ (H-torsion : Torsion d₊ K) (torsion₊ : Torsion (S₊ · d₊) d₊) where
    private
      -- ker d is torsion modulo row B.
      K-torsion : Torsion B K
      K-torsion = torsion-trans {A = B} {d₊} {K} torsion₊
        (proj₁ H-torsion , proj₁ (proj₂ H-torsion) , through-trans {A = vcat B d₊} {d₊} {scalar (proj₁ H-torsion) · K}
          (through-bottom {A = vcat B d₊} {B} {d₊} through-refl) (proj₂ (proj₂ H-torsion)))

      -- The rows of S·d are independent.
      S-independent : ∀ {q} (T : Matrix q k) → T · (S · d) ≋ O → T ≋ O
      S-independent T z i j = Cancellation.cancel-scalar integral (proj₁ (proj₂ moved))
        (trans (sym (scalar-· e T i j)) (trans (vanish i j) (sym (CommutativeRing.zeroʳ R e))))
        where
        moved = torsion-sub {A = B} {K} {T · S} (ker-fact d (T · S) (≋-trans (·-assoc T S d) z)) K-torsion
        e = proj₁ moved
        W = proj₁ (proj₂ (proj₂ moved))
        V = hcat (negM W) (scalar e · T)
        V-Δ : V · Δ ≋ O
        V-Δ = ≋-trans (hcat-product (negM W) (scalar e · T) B S) (≋-trans (⊞-cong (negM-· W B)
          (≋-trans (·-assoc (scalar e) T S) (≋-sym (proj₂ (proj₂ (proj₂ moved))))))
          (≋-trans (⊞-comm (negM (W · B)) (W · B)) (⊞-neg (W · B))))
        vanish : scalar e · T ≋ O
        vanish = ≋-trans (≋-sym (colR-hcat (negM W) (scalar e · T)))
          (λ i j → independent size Δ nz V V-Δ i (k₊ ↑ʳ j))

      Δ-torsion : Torsion Δ K
      Δ-torsion = proj₁ K-torsion , proj₁ (proj₂ K-torsion) ,
        through-trans {A = Δ} {B} {scalar (proj₁ K-torsion) · K} top (proj₂ (proj₂ K-torsion))

      -- Relations of ker d modulo Δ and modulo B agree.
      restrict : ∀ {q} (V : Matrix q _) → Through Δ (V · K) → Through B (V · K)
      restrict V (W , e) = colL {p = k₊} {k} W , ≋-trans (≋-sym (≋-trans (⊞-cong {A = colL {p = k₊} {k} W · B} ≋-refl
          (≋-trans (·-cong {B = S} (S-independent T T-zero) ≋-refl) (zero-· S)))
          (λ i j → CommutativeRing.+-identityʳ R _)))
        (≋-trans (≋-sym (split-product W B S)) e)
        where
        T = colR {p = k₊} {k} W
        T-zero : T · (S · d) ≋ O
        T-zero = ≋-trans (≋-sym (Δ-d W)) (≋-trans (·-cong {B = d} e ≋-refl)
          (≋-trans (·-assoc V K d) (≋-trans (·-cong {A = V} ≋-refl (ker-zero d)) (·-zeroʳ V))))

      -- row d/row (S·d) is the cokernel of [Δ ; ker d].
      rest : length (vcat Δ K) P.≡ index S d
      rest = length-span
        (through-trans {A = vcat Δ K} {vcat Δ K} {G} through-refl G-in)
        (through-vcat {A = G} {Δ} {K} (through-vcat {A = G} {B} {S}
          (Rel.lift B (O , ≋-trans (zero-· (S · d)) (≋-sym B-d))) (Rel.lift S through-refl))
          (Rel.lift K (O , ≋-trans (zero-· (S · d)) (≋-sym (ker-zero d)))))
        where
        module Rel = Relative wk (S · d) d
        G = relations (S · d) d
        W = proj₁ (Rel.realize G through-refl)
        WSd : W · (S · d) ≋ G · d
        WSd = proj₂ (Rel.realize G through-refl)
        cycles : (G ⊞ negM (W · S)) · d ≋ O
        cycles = ≋-trans (·-distribʳ-⊞ G (negM (W · S)) d) (≋-trans (⊞-cong {A = G · d} ≋-refl
          (≋-trans (negM-· (W · S) d) (λ i j → CommutativeRing.-‿cong R (≋-trans (·-assoc W S d) WSd i j)))) (⊞-neg (G · d)))
        G-in : Through (vcat Δ K) G
        G-in = through-cong {A = vcat Δ K} {(G ⊞ negM (W · S)) ⊞ (W · S)} {G}
          (λ i j → trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _)))
          (through-⊞ {A = vcat Δ K} {G ⊞ negM (W · S)} {W · S}
            (through-trans {A = vcat Δ K} {K} {G ⊞ negM (W · S)} (through-bottom {A = vcat Δ K} {Δ} {K} through-refl)
              (ker-fact d (G ⊞ negM (W · S)) cycles))
            (through-left {A = vcat Δ K} {S} W (through-trans {A = vcat Δ K} {Δ} {S}
              (through-top {A = vcat Δ K} {Δ} {K} through-refl) bottom)))

      B-length : length (relations B K) P.≡ index S₊ d₊ ℕ.+ length d₊
      B-length = P.trans (homology-length B d B-d K-torsion) (P.trans (split B d₊ torsion₊)
        (P.cong (index S₊ d₊ ℕ.+_) (length-span {A = vcat B d₊} {d₊}
          (through-bottom {A = vcat B d₊} {B} {d₊} through-refl)
          (through-vcat {A = d₊} {B} {d₊} (S₊ , ≋-refl) through-refl))))

    -- ℓ(H) + (e₊ + e) = v(det Δ).
    det-degree : length (relations d₊ K) ℕ.+ (index S₊ d₊ ℕ.+ index S d) P.≡ valuation U (det-of size Δ) nz
    det-degree = P.trans (P.trans (P.sym (NP.+-assoc h e₊ e)) (P.cong (ℕ._+ e) (P.trans (NP.+-comm h e₊)
        (P.sym (P.trans B-length (P.cong (e₊ ℕ.+_) (P.sym (homology-length d₊ d dd H-torsion))))))))
      (P.trans (P.cong₂ ℕ._+_ (P.sym (relations-length {A = Δ} {K} {B} {K} restrict
          (λ V t → through-trans {A = Δ} {B} {V · K} top t))) (P.sym rest))
        (P.trans (P.sym (split Δ K Δ-torsion)) (det-length size Δ nz)))
      where
      h = length (relations d₊ K)
      e₊ = index S₊ d₊
      e = index S d

------------------------------------------------------------------------
-- The whole complex

record TorsionBasis (X : Complex) : Set (c ⊔ ℓ) where
  field
    size : ℕ → ℕ
    rows : ∀ i → Matrix (size i) (dim X (suc i))
    count : ∀ i → size (suc i) ℕ.+ size i P.≡ dim X (suc i)

  Δ : ∀ i → Matrix (size (suc i) ℕ.+ size i) (dim X (suc i))
  Δ i = vcat (rows (suc i) · d X (suc i)) (rows i)

  field
    nonsingular : ∀ i → ¬ (det-of (count i) (Δ i) ≈ 0#)

  -- v(det Δᵢ).
  exponent : ℕ → ℕ
  exponent i = valuation U (det-of (count i) (Δ i)) (nonsingular i)

module _ (X : Complex) (𝒮 : TorsionBasis X) (N : ℕ) (bottom : dim X 0 P.≡ 0) (top : dim X (suc N) P.≡ 0)
  (finite : ∀ i → i < N → FiniteLength X i) where
  open TorsionBasis 𝒮

  private
    e : ℕ → ℕ
    e i = index (rows i) (d X i)

    torsion : ∀ i → Torsion (rows i · d X i) (d X i)
    torsion i = index-torsion (rows (suc i)) (rows i) (d X (suc i)) (d X i) (d² X i) (count i) (nonsingular i)

    in-degree : ∀ i → i < N → length (homology X i) ℕ.+ (e (suc i) ℕ.+ e i) P.≡ exponent i ℕ.+ 0
    in-degree i lt = P.trans (det-degree (rows (suc i)) (rows i) (d X (suc i)) (d X i) (d² X i) (count i) (nonsingular i)
      (rank-torsion {A = d X (suc i)} {kernel (d X i)} (finite i lt)) (torsion (suc i))) (P.sym (NP.+-identityʳ _))

    zero-index : ∀ {k a a₋} (S : Matrix k a) (d : Matrix a a₋) → Through (S · d) d → index S d P.≡ 0
    zero-index S d t = trivial-length (relations (S · d) d) (Relative.lift wk (S · d) d I
      (through-cong {A = S · d} {d} {I · d} (≋-sym (·-identityˡ d)) t))

    no-columns : ∀ {a k n} → n P.≡ 0 → (A : Matrix a n) (B : Matrix k n) → Through A B
    no-columns P.refl A B = O , λ _ ()
    no-rows : ∀ {a k n} → k P.≡ 0 → (A : Matrix a n) (B : Matrix k n) → Through A B
    no-rows P.refl A B = O , λ ()

    zeros : ∀ N → alternating (λ _ → 0) N P.≡ + 0
    zeros zero = P.refl
    zeros (suc N) = P.cong (λ z → + 0 ℤ.- z) (zeros N)

  determinants : χ X N P.≡ alternating exponent N
  determinants = P.trans (P.sym (P.trans (P.cong (λ z → χ X N ℤ.+ + z)
      (zero-index (rows 0) (d X 0) (no-columns bottom (rows 0 · d X 0) (d X 0)))) (ZP.+-identityʳ (χ X N))))
    (P.trans (telescope (λ i → length (homology X i)) e exponent (λ _ → 0) N in-degree
        (zero-index (rows N) (d X N) (no-rows top (rows N · d X N) (d X N))))
      (P.trans (P.cong (λ z → alternating exponent N ℤ.+ z) (zeros N)) (ZP.+-identityʳ (alternating exponent N))))
