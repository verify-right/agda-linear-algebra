{-# OPTIONS --safe --without-K #-}
-- The index of a polynomial lattice over the local ring O = K[t]_(t).
--
-- Let T be an n × n matrix over K[t] with det T ≠ 0, viewed over O through K[t] → O.
-- `local-lattice-index` is a K-linear isomorphism O^n / T·O^n ≅ K^k with k = k₀ + ⋯ + k_{n−1}, where
-- dᵢ = t^{kᵢ}·uᵢ, uᵢ(0) ≠ 0, are the Smith pivots of T over K[t] (`split-X`).
-- Proof: the K[t] Smith form U·T·V = diag(d) stays an equivalence over O, since entrywise embedding preserves
-- products and identities (`embed-·`, `embed-I`, `embed-equivalent`). So O^n/T·O^n ≅ ⊕ O/(dᵢ)
-- (`Matrix.QuotientRelation.cong-equivalent`, `Matrix.QuotientDiagonal`), uᵢ is a unit of O (`unit`), and
-- O/(t^{kᵢ}·uᵢ) ≅ K^{kᵢ} (`Algebra.Polynomial.LocalQuotientCoordinates.unit-quotient`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7 (modules over a principal ideal domain);
--   M. F. Atiyah and I. G. Macdonald, Introduction to Commutative Algebra, Ch. 3 (localization).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.LocalLatticeIndex {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; _·_; ·-cong)
open import Algebra.Polynomial.LocalAtZero isField _≟_ inverse 1≢0
open import Algebra.Polynomial.Degree isField _≟_ using (Zero)
open import Algebra.Polynomial.LocalQuotientCoordinates isField _≟_ inverse 1≢0 using (ModL; unit-quotient; module CSL; _∙_)
open import Algebra.PolynomialEuclidean isField _≟_ inverse 1≢0 using (euclidean; measure; smith; Result)
open import Polynomial.ListRing Ring using (X-shift)
open import Polynomial.ListTaylor Ring using (pow)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
import Matrix.Base
import Matrix.Equivalence
import Matrix.QuotientRelation
import Matrix.QuotientDiagonal
import Algebra.DiagonalCoordinates
open import Algebra.SmithDivisors polyRing using (factor; product)
open import Algebra.SmithEntries polyRing using (δ; smith-entry)
open import Algebra.SmithDeterminantValuation polyRing euclidean measure using (det-associate; zero-pivot)
open import Matrix.Determinant polyRing using (det)

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing
  module L = CommutativeRing localRing
  module MP = Matrix.Base (CommutativeRing.semiring polyRing)
  module MO = Matrix.Base (CommutativeRing.semiring localRing)
  module EP = Matrix.Equivalence polyRing
  module EO = Matrix.Equivalence localRing
  module QO = Matrix.QuotientRelation localRing
  module DO = Matrix.QuotientDiagonal localRing

module DC = Algebra.DiagonalCoordinates Ring (λ a → a ≟ 0#) inverse 1≢0 localRing _∙_ (L.+-identityˡ 0ᴸ)

------------------------------------------------------------------------
-- A nonzero polynomial is t^k times a polynomial with nonzero constant term.

split-X : ∀ p → ¬ Zero p → Σ ℕ λ k → Σ Poly λ u → Regular u × p ≈ₚ pow X k *ₚ u
split-X [] nz = ⊥-elim (nz ≈-refl)
split-X (a ∷ w) nz with a ≟ 0#
... | no a≢0 = 0 , a ∷ w , a≢0 , ≈-sym (PR.*-identityˡ (a ∷ w))
... | yes a≡0 = suc k , u , ru , ≈-trans aw≈Xw (≈-trans (*-cong (≈-refl {X}) w≈) (≈-sym (PR.*-assoc X (pow X k) u)))
  where
  aw≈Xw : (a ∷ w) ≈ₚ X *ₚ w
  aw≈Xw = ≈-trans (cons-cong a≡0 (≈-refl {w})) (≈-sym (X-shift w))
  nz′ : ¬ Zero w
  nz′ z = nz (≈-trans aw≈Xw (≈-trans (*-cong (≈-refl {X}) z) (PR.zeroʳ X)))
  rec = split-X w nz′
  k = proj₁ rec
  u = proj₁ (proj₂ rec)
  ru = proj₁ (proj₂ (proj₂ rec))
  w≈ = proj₂ (proj₂ (proj₂ rec))

------------------------------------------------------------------------
-- Embedding matrices.

embedᴹ : ∀ {m n} → MP.Matrix m n → MO.Matrix m n
embedᴹ M i j = embed (M i j)

-- x ≈ᴸ y unfolds to an equation of polynomials, so Agda cannot infer x and y; these take them explicitly.
private
  rfl : ∀ x → x ≈ᴸ x
  rfl x = ≈ᴸ-refl {x}
  trn : ∀ x y z → x ≈ᴸ y → y ≈ᴸ z → x ≈ᴸ z
  trn x y z = ≈ᴸ-trans {x} {y} {z}
  sy : ∀ x y → x ≈ᴸ y → y ≈ᴸ x
  sy x y = ≈ᴸ-sym {x} {y}
  rflᴹ : ∀ {m n} (M : MO.Matrix m n) → M MO.≋ M
  rflᴹ M i j = rfl (M i j)
  trnᴹ : ∀ {m n} (M N P : MO.Matrix m n) → M MO.≋ N → N MO.≋ P → M MO.≋ P
  trnᴹ M N P e f i j = trn (M i j) (N i j) (P i j) (e i j) (f i j)
  syᴹ : ∀ {m n} (M N : MO.Matrix m n) → M MO.≋ N → N MO.≋ M
  syᴹ M N e i j = sy (M i j) (N i j) (e i j)

  embed-sum : ∀ {k} (g : Fin k → Poly) → embed (MP.sum g) ≈ᴸ MO.sum (λ l → embed (g l))
  embed-sum {zero} g = rfl 0ᴸ
  embed-sum {suc k} g = trn (embed (MP.sum g)) (embed (g Fin.zero) +ᴸ embed (MP.sum (λ l → g (Fin.suc l)))) (MO.sum (λ l → embed (g l)))
    (embed-+ (g Fin.zero) (MP.sum (λ l → g (Fin.suc l))))
    (+ᴸ-cong {embed (g Fin.zero)} {embed (g Fin.zero)} {embed (MP.sum (λ l → g (Fin.suc l)))} {MO.sum (λ l → embed (g (Fin.suc l)))}
      (rfl (embed (g Fin.zero))) (embed-sum (λ l → g (Fin.suc l))))

embed-· : ∀ {m k n} (M : MP.Matrix m k) (N : MP.Matrix k n) → embedᴹ (M MP.· N) MO.≋ (embedᴹ M MO.· embedᴹ N)
embed-· {k = k} M N i j = trn (embed ((M MP.· N) i j)) (MO.sum (λ l → embed (M i l *ₚ N l j))) ((embedᴹ M MO.· embedᴹ N) i j)
  (embed-sum (λ l → M i l *ₚ N l j))
  (MO.sum-cong-≋ {k} {λ l → embed (M i l *ₚ N l j)} {λ l → embed (M i l) *ᴸ embed (N l j)} (λ l → embed-* (M i l) (N l j)))

embed-I : ∀ {n} → embedᴹ (MP.I {n}) MO.≋ MO.I
embed-I Fin.zero Fin.zero = rfl 1ᴸ
embed-I Fin.zero (Fin.suc j) = rfl 0ᴸ
embed-I (Fin.suc i) Fin.zero = rfl 0ᴸ
embed-I (Fin.suc i) (Fin.suc j) = embed-I i j

embed-≋ : ∀ {m n} {M N : MP.Matrix m n} → M MP.≋ N → embedᴹ M MO.≋ embedᴹ N
embed-≋ {M = M} {N} e i j = embed-cong {M i j} {N i j} (e i j)

embed-invertible : ∀ {n} {U : MP.Matrix n n} → EP.Invertible U → EO.Invertible (embedᴹ U)
embed-invertible {U = U} u = record
  { inverse = embedᴹ U⁻
  ; left = trnᴹ (embedᴹ U⁻ MO.· embedᴹ U) (embedᴹ (U⁻ MP.· U)) MO.I (syᴹ (embedᴹ (U⁻ MP.· U)) (embedᴹ U⁻ MO.· embedᴹ U) (embed-· U⁻ U))
      (trnᴹ (embedᴹ (U⁻ MP.· U)) (embedᴹ MP.I) MO.I (embed-≋ {M = U⁻ MP.· U} {MP.I} (EP.left u)) embed-I)
  ; right = trnᴹ (embedᴹ U MO.· embedᴹ U⁻) (embedᴹ (U MP.· U⁻)) MO.I (syᴹ (embedᴹ (U MP.· U⁻)) (embedᴹ U MO.· embedᴹ U⁻) (embed-· U U⁻))
      (trnᴹ (embedᴹ (U MP.· U⁻)) (embedᴹ MP.I) MO.I (embed-≋ {M = U MP.· U⁻} {MP.I} (EP.right u)) embed-I)
  }
  where
  U⁻ = EP.inverse u

embed-equivalent : ∀ {m n} {M N : MP.Matrix m n} → EP.Equivalent M N → EO.Equivalent (embedᴹ M) (embedᴹ N)
embed-equivalent {M = M} {N} E = record
  { left-factor = embedᴹ U
  ; right-factor = embedᴹ V
  ; left-invertible = embed-invertible (EP.left-invertible E)
  ; right-invertible = embed-invertible (EP.right-invertible E)
  ; certificate = trnᴹ (embedᴹ U MO.· embedᴹ M MO.· embedᴹ V) (embedᴹ (U MP.· M MP.· V)) (embedᴹ N)
      (syᴹ (embedᴹ (U MP.· M MP.· V)) (embedᴹ U MO.· embedᴹ M MO.· embedᴹ V)
        (trnᴹ (embedᴹ (U MP.· M MP.· V)) (embedᴹ (U MP.· M) MO.· embedᴹ V) (embedᴹ U MO.· embedᴹ M MO.· embedᴹ V)
          (embed-· (U MP.· M) V)
          (MO.·-cong {A = embedᴹ (U MP.· M)} {embedᴹ U MO.· embedᴹ M} {embedᴹ V} {embedᴹ V} (embed-· U M) (rflᴹ (embedᴹ V)))))
      (embed-≋ {M = U MP.· M MP.· V} {N} (EP.certificate E))
  }
  where
  U = EP.left-factor E
  V = EP.right-factor E

------------------------------------------------------------------------
-- The index.

module _ {n : ℕ} (T : MP.Matrix n n) (nz : ¬ Zero (det T)) where
  private
    r = smith T
    s = Result.normal r
    E = embed-equivalent (Result.equivalent r)
    Dm = embedᴹ (Result.D r)
    U = EO.left-factor E
    U⁻¹ = EO.inverse (EO.left-invertible E)

    p : Fin n → Poly
    p i = factor s (toℕ i)

    δ≈I : ∀ {m} (i j : Fin m) → δ i j ≈ₚ MP.I i j
    δ≈I Fin.zero Fin.zero = ≈-refl
    δ≈I Fin.zero (Fin.suc j) = ≈-refl
    δ≈I (Fin.suc i) Fin.zero = ≈-refl
    δ≈I (Fin.suc i) (Fin.suc j) = δ≈I i j

    pO : Fin n → Loc
    pO i = embed (p i)

    D≋ : Dm MO.≋ DO.diag pO
    D≋ i j = trn (Dm i j) (embed (MP.I i j *ₚ p i)) (DO.diag pO i j)
      (embed-cong {Result.D r i j} {MP.I i j *ₚ p i} (≈-trans (smith-entry s i j) (≈-trans (PR.*-congˡ {factor s (toℕ i)} (δ≈I i j))
        (PR.*-comm (p i) (MP.I i j)))))
      (trn (embed (MP.I i j *ₚ p i)) (embed (MP.I i j) *ᴸ pO i) (DO.diag pO i j) (embed-* (MP.I i j) (p i))
        (*ᴸ-cong {embed (MP.I i j)} {MO.I i j} {pO i} {pO i} (embed-I i j) (rfl (pO i))))

    assoc = det-associate r

    p-nz : ∀ i → ¬ Zero (p i)
    p-nz i z = nz (≈-trans (proj₂ (proj₂ assoc)) (≈-trans (PR.*-congʳ {proj₁ (proj₂ assoc)}
      (zero-pivot n (factor s) (toℕ i) (FinP.toℕ<n i) z)) (PR.zeroˡ (proj₁ (proj₂ assoc)))))

  -- dᵢ = t^{kᵢ}·uᵢ with uᵢ(0) ≠ 0.
  exponent : Fin n → ℕ
  exponent i = proj₁ (split-X (p i) (p-nz i))

  private
    u : Fin n → Poly
    u i = proj₁ (proj₂ (split-X (p i) (p-nz i)))
    ru : ∀ i → Regular (u i)
    ru i = proj₁ (proj₂ (proj₂ (split-X (p i) (p-nz i))))
    p≈ : ∀ i → p i ≈ₚ pow X (exponent i) *ₚ u i
    p≈ i = proj₂ (proj₂ (proj₂ (split-X (p i) (p-nz i))))

    g≈ : ∀ i → pO i ≈ᴸ embed (pow X (exponent i)) *ᴸ embed (u i)
    g≈ i = trn (pO i) (embed (pow X (exponent i) *ₚ u i)) (embed (pow X (exponent i)) *ᴸ embed (u i))
      (embed-cong {p i} {pow X (exponent i) *ₚ u i} (p≈ i)) (embed-* (pow X (exponent i)) (u i))

    resp : ∀ {g g′ x y} → g ≈ᴸ g′ → ModL g x y → ModL g′ x y
    resp {g} {g′} {x} {y} e (z , q) = z , trn x (y +ᴸ g *ᴸ z) (y +ᴸ g′ *ᴸ z) q
      (+ᴸ-cong {y} {y} {g *ᴸ z} {g′ *ᴸ z} (rfl y) (*ᴸ-cong {g} {g′} {z} {z} e (rfl z)))

    component : ∀ i → DC.Sys₁ (ModL (pO i)) (exponent i)
    component i = CSL.relabel (λ {x} {y} → resp {g} {pO i} {x} {y} (sy (pO i) g (g≈ i))) (λ {x} {y} → resp {pO i} {g} {x} {y} (g≈ i))
      (unit-quotient (exponent i) {embed (u i)} {proj₁ (unit (embed (u i)) (ru i))} (proj₂ (unit (embed (u i)) (ru i))))
      where g = embed (pow X (exponent i)) *ᴸ embed (u i)

    S-diag : DC.SysC n (QO.Cong Dm) (DC.total exponent)
    S-diag = DC.relabelC
      (λ {v} {w} c → QO.cong-resp {M = DO.diag pO} {Dm} {v} {v} {w} {w} (syᴹ Dm (DO.diag pO) D≋) (rflᴹ v) (rflᴹ w) (DO.diag-cong pO {v} {w} c))
      (λ {v} {w} c → DO.cong-diag pO {v} {w} (QO.cong-resp {M = Dm} {DO.diag pO} {v} {v} {w} {w} D≋ (rflᴹ v) (rflᴹ w) c))
      (DC.columns (λ i → ModL (pO i)) exponent component)

    S-U : DC.SysC n (λ v w → QO.Cong Dm (U MO.· v) (U MO.· w)) (DC.total exponent)
    S-U = DC.pullbackC (U MO.·_) (U⁻¹ MO.·_) (λ {v} {w} f → MO.·-cong {A = U} {U} {v} {w} (rflᴹ U) f)
      (λ v w → QO.·-distribˡ U v w)
      (λ a v i j → scalar a v i j)
      (λ v → trnᴹ (U MO.· (U⁻¹ MO.· v)) ((U MO.· U⁻¹) MO.· v) v (syᴹ ((U MO.· U⁻¹) MO.· v) (U MO.· (U⁻¹ MO.· v)) (MO.·-assoc U U⁻¹ v))
        (trnᴹ ((U MO.· U⁻¹) MO.· v) (MO.I MO.· v) v
          (MO.·-cong {A = U MO.· U⁻¹} {MO.I} {v} {v} (EO.right (EO.left-invertible E)) (rflᴹ v)) (MO.·-identityˡ v)))
      S-diag
      where
      scalar : ∀ a (v : QO.Col n) i j → (U MO.· (a DC.⋆ v)) i j ≈ᴸ (a DC.⋆ (U MO.· v)) i j
      scalar a v i j = trn ((U MO.· (a DC.⋆ v)) i j) (MO.sum (λ l → c *ᴸ (U i l *ᴸ v l j))) ((a DC.⋆ (U MO.· v)) i j)
        (MO.sum-cong-≋ {n} {λ l → U i l *ᴸ (c *ᴸ v l j)} {λ l → c *ᴸ (U i l *ᴸ v l j)} (λ l →
          trn (U i l *ᴸ (c *ᴸ v l j)) ((U i l *ᴸ c) *ᴸ v l j) (c *ᴸ (U i l *ᴸ v l j))
            (sy ((U i l *ᴸ c) *ᴸ v l j) (U i l *ᴸ (c *ᴸ v l j)) (L.*-assoc (U i l) c (v l j)))
            (trn ((U i l *ᴸ c) *ᴸ v l j) ((c *ᴸ U i l) *ᴸ v l j) (c *ᴸ (U i l *ᴸ v l j))
              (*ᴸ-cong {U i l *ᴸ c} {c *ᴸ U i l} {v l j} {v l j} (L.*-comm (U i l) c) (rfl (v l j)))
              (L.*-assoc c (U i l) (v l j)))))
        (sy (c *ᴸ MO.sum (λ l → U i l *ᴸ v l j)) (MO.sum (λ l → c *ᴸ (U i l *ᴸ v l j))) (MO.*-distribˡ-sum c (λ l → U i l *ᴸ v l j)))
        where c = embed (const a)

  -- O^n / T·O^n ≅ K^(k₀ + ⋯ + k_{n−1}).
  local-lattice-index : DC.SysC n (QO.Cong (embedᴹ T)) (DC.total exponent)
  local-lattice-index = DC.relabelC (λ {v} {w} → QO.cong-equivalent⁻ E {v} {w}) (λ {v} {w} → QO.cong-equivalent E {v} {w}) S-U

  -- The pivots: dᵢ = t^{kᵢ}·uᵢ with uᵢ(0) ≠ 0.
  pivot-split : ∀ i → Σ Poly λ w → Regular w × factor s (toℕ i) ≈ₚ pow X (exponent i) *ₚ w
  pivot-split i = u i , ru i , p≈ i
