{-# OPTIONS --safe --without-K #-}
-- Minors and compound matrices over a commutative ring.
--
-- For A (m × n) and index words I ∈ (Fin m)ᵈ, J ∈ (Fin n)ᵈ, `minor A I J`
-- is the determinant of the d × d matrix (A_{Iₐ,J_b}). The compound matrix
-- C_d(A) is the family of these minors indexed by pairs of increasing words
-- (d-element subsets); `compound`. Sums over d-element subsets are sums over
-- all words weighted by `increasing-weight` (`Σinc`).
-- Results:
--   * `minor-product`: det((AB)_{I,J}) = Σ_K det(A_{I,K})·det(B_{K,J})
--     (Cauchy–Binet for arbitrary rectangular A, B and arbitrary I, J);
--   * `compound-product`: C_d(AB) = C_d(A) ⊛ C_d(B), `⊛` being the
--     product of kernels over d-element subsets; `compound-identity`:
--     C_d(I) = δ; `⊛-identityˡ`, `⊛-identityʳ`;
--   * `minor-transpose`: C_d(Aᵀ) = C_d(A)ᵀ;
--   * `minor-wide`: if d > k, every d × d minor of an m × k times k × n
--     product vanishes (there are no d-element subsets of Fin k);
--   * `Matrix.Compound.BaseChange.minor-hom`: C_d commutes with ring
--     homomorphisms;
--   * `gram-determinant`: for A (m × k), det(AᵀA) = Σ_K det(A_{K,*})²
--     over the k-element subsets K of Fin m (zero when k > m).
-- Proofs reduce to `Matrix.CauchyBinet.cauchy-binet` and
-- `Matrix.Determinant.Transpose.det-transpose`; no second determinant is
-- defined.
-- References: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea,
--   1959, Chapter I, §2 (Binet–Cauchy formula) and §4 (compound matrices,
--   Theorem 1: C_d(AB) = C_d(A)·C_d(B)); R. A. Horn and C. R. Johnson,
--   Matrix Analysis, 2nd ed., Cambridge University Press, 2013, §0.8.1
--   (Cauchy–Binet) and §0.8.2 (compound matrices). Constructive
--   counterpart of Mathlib's `Matrix.det_mul` extended to minors.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Compound {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate; allFin)
open import Data.Vec.Properties using (map-∘; tabulate∘lookup; tabulate-∘; lookup-allFin; tabulate-cong)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Matrix.Base semiring using (Matrix; _·_)
import Matrix.Base semiring as MB
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)
open import Matrix.Determinant R
open import Matrix.Determinant.Sign R using (Increasing; increasing?; increasing-bound)
open import Matrix.CauchyBinet R
import Matrix.Determinant.Transpose

private
  variable m n k d : ℕ

------------------------------------------------------------------------
-- Minors and sums over subsets

Word : ℕ → ℕ → Set
Word n d = Vec (Fin n) d

-- det(A_{I,J}): rows I, columns J.
minor : Matrix m n → Word m d → Word n d → Carrier
minor A I J = D (map (λ i → restrict J (A i)) I)

-- Sum over the d-element subsets of Fin n.
Σinc : (Word n d → Carrier) → Carrier
Σinc {n} {d} F = box {m = n} {d = d} (λ S → increasing-weight S * F S)

Σinc-cong : ∀ {F G : Word n d → Carrier} → (∀ S → F S ≈ G S) → Σinc F ≈ Σinc G
Σinc-cong {n} {d} e = box-cong {m = n} {d = d} (λ S → *-congˡ (e S))

-- No d-element subsets of Fin n when d > n.
Σinc-wide : (F : Word n d → Carrier) → n ℕ.< d → Σinc F ≈ 0#
Σinc-wide {n} {d} F n<d = trans (box-cong {m = n} {d = d} {G = λ _ → 0#} (λ S → zero-weight S)) (box-const-zero {m = n} {d = d})
  where
  zero-weight : ∀ S → increasing-weight S * F S ≈ 0#
  zero-weight S with increasing? 0 S
  ... | yes inc = ⊥-elim (Data.Nat.Properties.<⇒≱ n<d (increasing-bound S inc))
    where import Data.Nat.Properties
  ... | no _ = zeroˡ _

-- Kernels on d-element subsets and their product.
Kernel : ℕ → ℕ → ℕ → Set c
Kernel m n d = Word m d → Word n d → Carrier

infixl 7 _⊛_
_⊛_ : ∀ {m k n} → Kernel m k d → Kernel k n d → Kernel m n d
(F ⊛ G) I J = Σinc (λ K → F I K * G K J)

compound : ∀ d → Matrix m n → Kernel m n d
compound d = minor

-- The kernel of the identity: 1 on equal words.
δ : Kernel n n d
δ I J = term (map MB.I I) J

------------------------------------------------------------------------
-- Cauchy–Binet for minors

minor-product : (A : Matrix m k) (B : Matrix k n) (I : Word m d) (J : Word n d) →
  minor (A · B) I J ≈ Σinc (λ K → minor A I K * minor B K J)
minor-product {k = k} {d = d} A B I J = begin
  minor (A · B) I J
    ≈⟨ reflexive (P.cong D (map-∘ (λ r j → sum (λ l → r l * restrict J (B l) j)) A I)) ⟩
  D (rows-times (map A I) (λ l → restrict J (B l)))
    ≈⟨ cauchy-binet (map A I) (λ l → restrict J (B l)) ⟩
  box {m = k} {d = d} (λ S → increasing-weight S * (D (map (λ l → restrict J (B l)) S) * D (map (restrict S) (map A I))))
    ≈⟨ box-cong {m = k} {d = d} swap ⟩
  Σinc (λ K → minor A I K * minor B K J) ∎
  where
  swap : ∀ S → increasing-weight S * (D (map (λ l → restrict J (B l)) S) * D (map (restrict S) (map A I)))
             ≈ increasing-weight S * (minor A I S * minor B S J)
  swap S = *-congˡ (trans (*-comm _ _) (*-cong refl′ refl))
    where
    refl′ : D (map (restrict S) (map A I)) ≈ minor A I S
    refl′ = reflexive (P.cong D (P.sym (map-∘ (restrict S) A I)))

compound-product : (A : Matrix m k) (B : Matrix k n) (I : Word m d) (J : Word n d) →
  compound d (A · B) I J ≈ (compound d A ⊛ compound d B) I J
compound-product = minor-product

-- Every d × d minor of a product through Fin k vanishes when d > k.
minor-wide : (A : Matrix m k) (B : Matrix k n) (I : Word m d) (J : Word n d) → k ℕ.< d → minor (A · B) I J ≈ 0#
minor-wide A B I J k<d = trans (minor-product A B I J) (Σinc-wide _ k<d)

------------------------------------------------------------------------
-- Identity

private
  weight-increasing : (w : Word n d) → Increasing 0 w → increasing-weight w ≈ 1#
  weight-increasing w inc with increasing? 0 w
  ... | yes _ = refl
  ... | no ¬inc = ⊥-elim (¬inc inc)

compound-identity : (I J : Word n d) → Increasing 0 I → Increasing 0 J → minor MB.I I J ≈ δ I J
compound-identity I J incI incJ = trans (reflexive (P.cong D (map-∘ (restrict J) MB.I I))) (unit-minor-increasing J I incJ incI)

δ-sym : (I J : Word n d) → δ I J ≈ δ J I
δ-sym I J with ≡-dec _≟_ I J
  where open import Data.Vec.Properties using (≡-dec)
        open import Data.Fin.Properties using (_≟_)
... | yes P.refl = trans (term-units-same I) (sym (term-units-same I))
... | no ne = trans (term-units-diff I J ne) (sym (term-units-diff J I (λ e → ne (P.sym e))))

⊛-identityˡ : (F : Kernel n m d) (I : Word n d) (J : Word m d) → Increasing 0 I → (δ ⊛ F) I J ≈ F I J
⊛-identityˡ {n} {m} {d} F I J inc = begin
  box {m = n} {d = d} (λ K → increasing-weight K * (δ I K * F K J))
    ≈⟨ box-cong {m = n} {d = d} (λ K → solve 3 (λ w x f → w :* (x :* f) := x :* (w :* f)) refl (increasing-weight K) (δ I K) (F K J)) ⟩
  box {m = n} {d = d} (λ K → term (map MB.I I) K * (increasing-weight K * F K J))
    ≈⟨ pick I (λ K → increasing-weight K * F K J) ⟩
  increasing-weight I * F I J
    ≈⟨ trans (*-congʳ (weight-increasing I inc)) (*-identityˡ _) ⟩
  F I J ∎

⊛-identityʳ : (F : Kernel n m d) (I : Word n d) (J : Word m d) → Increasing 0 J → (F ⊛ δ) I J ≈ F I J
⊛-identityʳ {n} {m} {d} F I J inc = begin
  box {m = m} {d = d} (λ K → increasing-weight K * (F I K * δ K J))
    ≈⟨ box-cong {m = m} {d = d} (λ K → trans (*-congˡ (*-congˡ (δ-sym K J))) (solve 3 (λ w f x → w :* (f :* x) := x :* (w :* f)) refl (increasing-weight K) (F I K) (δ J K))) ⟩
  box {m = m} {d = d} (λ K → term (map MB.I J) K * (increasing-weight K * F I K))
    ≈⟨ pick J (λ K → increasing-weight K * F I K) ⟩
  increasing-weight J * F I J
    ≈⟨ trans (*-congʳ (weight-increasing J inc)) (*-identityˡ _) ⟩
  F I J ∎

------------------------------------------------------------------------
-- Transpose and square matrices

private
  tabulate-rows : ∀ {m n d} (A : Matrix m n) (I : Word m d) (J : Word n d) →
    map (λ i → restrict J (A i)) I ≡ tabulate (λ a b → A (lookup I a) (lookup J b))
  tabulate-rows A I J = P.trans (P.cong (map (λ i → restrict J (A i))) (P.sym (tabulate∘lookup I)))
    (P.sym (tabulate-∘ (λ i → restrict J (A i)) (lookup I)))

-- A minor is the determinant of the extracted square matrix.
minor-det : (A : Matrix m n) (I : Word m d) (J : Word n d) → minor A I J ≈ det (λ a b → A (lookup I a) (lookup J b))
minor-det A I J = reflexive (P.cong D (tabulate-rows A I J))

minor-transpose : (A : Matrix m n) (I : Word m d) (J : Word n d) → minor (λ j i → A i j) J I ≈ minor A I J
minor-transpose A I J = trans (minor-det (λ j i → A i j) J I) (trans (det-transpose-of (λ a b → A (lookup I a) (lookup J b))) (sym (minor-det A I J)))
  where
  det-transpose-of : (M : Matrix d d) → det (λ a b → M b a) ≈ det M
  det-transpose-of M = Matrix.Determinant.Transpose.det-transpose R M

-- C_d(Aᵀ) = C_d(A)ᵀ is `minor-transpose`; the compound of a product of
-- transposes follows from `minor-product`.

------------------------------------------------------------------------
-- Gram determinant

-- The d-element subsets of Fin m index the d × d minors A_{K,*} of A (m × d).
gram-determinant : (A : Matrix m d) →
  det ((λ a i → A i a) · A) ≈ Σinc (λ K → minor A K (allFin d) * minor A K (allFin d))
gram-determinant {m} {d} A = begin
  det G
    ≈⟨ id-minor ⟩
  det (λ a b → G (lookup (allFin d) a) (lookup (allFin d) b))
    ≈⟨ minor-det G (allFin d) (allFin d) ⟨
  minor G (allFin d) (allFin d)
    ≈⟨ minor-product (λ a i → A i a) A (allFin d) (allFin d) ⟩
  Σinc (λ K → minor (λ a i → A i a) (allFin d) K * minor A K (allFin d))
    ≈⟨ Σinc-cong (λ K → *-congʳ (minor-transpose A K (allFin d))) ⟩
  Σinc (λ K → minor A K (allFin d) * minor A K (allFin d)) ∎
  where
  G : Matrix d d
  G = (λ a i → A i a) · A

  id-minor : det G ≈ det (λ a b → G (lookup (allFin d) a) (lookup (allFin d) b))
  id-minor = det-cong {M = G} (λ a b → reflexive (P.cong₂ G (P.sym (lookup-allFin a)) (P.sym (lookup-allFin b))))
