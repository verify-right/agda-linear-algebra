{-# OPTIONS --safe --without-K #-}
-- The Euler characteristic of homology lengths is additive on short exact sequences.
--
-- A complex X has free modules X₀, X₁, … and differentials d i : Xᵢ₊₁ → Xᵢ, as matrices acting on rows. Its homology at
-- Xᵢ₊₁ is Hᵢ(X) = ker (d i)/row (d (i+1)), presented by `homology X i`, and ℓ is the length of its π-primary part.
--   χ X N = ℓ(H₀) − ℓ(H₁) + … ± ℓ(H_{N−1}).
-- `additive`: let 0 → A → B → C → 0 be exact in each degree, with A₀ = 0 and C_{N+1} = 0. If Hᵢ(A) and Hᵢ(C) have finite
-- length for i < N, then χ B N = χ A N + χ C N; `finite` shows that Hᵢ(B) has finite length too. A complex in degrees
-- 1, …, N satisfies both boundary conditions; X₀ = 0 is the target of the last differential.
-- `χ-differentials`: χ X N is also the alternating sum of the torsion lengths of the matrices d (i+1).
--
-- Finite length is needed. For 0 → ℤ[0] → (p : ℤ → ℤ) → ℤ[1] → 0 the torsion lengths are 0 for ℤ[0] and ℤ[1], but
-- the middle complex has homology ℤ/p.
--
-- Proof. A surjection onto a free module splits, so B is isomorphic to a complex with differentials [dA 0 ; φ dC], the
-- cone of φ up to shift and signs. `ConnectingLength.degree` gives in each degree
--   ℓ(Hᵢ(B)) + (cᵢ₊₁ + cᵢ) = ℓ(Hᵢ(A)) + ℓ(Hᵢ(C)),
-- where cᵢ is the length of the image of the connecting map. The cᵢ cancel in the alternating sum; c₀ = c_N = 0.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. XX, §3, Theorem 3.1.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Freyd.Kernel
import Algebra.UniformizerValuation
module Algebra.EulerLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (wk : Freyd.Kernel.WeakKernel R)
  (U : Algebra.UniformizerValuation.Uniformizer R)
  where

open CommutativeRing R using (semiring; 1#)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (vcat; hcat; vcat-·; ·-hcat; hcat-vcat; vcat-cong; hcat-cong)
open import Matrix.RowSpanOrder R
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ⊞-comm; ·-distribʳ-⊞; ·-distribˡ-⊞)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.RelativeImage R using (Through; module Relative)
open Freyd.Kernel.WeakKernel wk using (ker; ker-zero; ker-fact)
import Algebra.EuclideanSmith R E M as S
open import Algebra.TorsionLength R E M using (rank; 1≉0)
open import Algebra.HomologyLength R E M wk U
open import Algebra.ConnectingLength R E M wk U

------------------------------------------------------------------------
-- Alternating sums

alternating : (ℕ → ℕ) → ℕ → ℤ
alternating f zero = + 0
alternating f (suc N) = + f 0 ℤ.- alternating (λ i → f (suc i)) N

alternating-cong : ∀ {f g} N → (∀ i → i < N → f i P.≡ g i) → alternating f N P.≡ alternating g N
alternating-cong zero e = P.refl
alternating-cong (suc N) e = P.cong₂ (λ x y → + x ℤ.- y) (e 0 (s≤s z≤n)) (alternating-cong N (λ i lt → e (suc i) (s≤s lt)))

-- If bᵢ + (cᵢ₊₁ + cᵢ) = xᵢ + yᵢ and c_N = 0, the alternating sums satisfy Σb + c₀ = Σx + Σy.
telescope : ∀ (b c x y : ℕ → ℕ) N → (∀ i → i < N → b i ℕ.+ (c (suc i) ℕ.+ c i) P.≡ x i ℕ.+ y i) → c N P.≡ 0 →
  alternating b N ℤ.+ + c 0 P.≡ alternating x N ℤ.+ alternating y N
telescope b c x y zero e z = P.cong (λ t → + 0 ℤ.+ + t) z
telescope b c x y (suc N) e z = begin
  (+ b 0 ℤ.- β) ℤ.+ + c 0
    ≡⟨ solve 4 (λ u v w t → (u :- v) :+ w := (u :+ (t :+ w)) :- (v :+ t)) P.refl (+ b 0) β (+ c 0) (+ c 1) ⟩
  (+ b 0 ℤ.+ (+ c 1 ℤ.+ + c 0)) ℤ.- (β ℤ.+ + c 1)
    ≡⟨ P.cong₂ ℤ._-_ (P.cong +_ (e 0 (s≤s z≤n)))
         (telescope (λ i → b (suc i)) (λ i → c (suc i)) (λ i → x (suc i)) (λ i → y (suc i)) N (λ i lt → e (suc i) (s≤s lt)) z) ⟩
  (+ x 0 ℤ.+ + y 0) ℤ.- (ξ ℤ.+ η)
    ≡⟨ solve 4 (λ u v w t → (u :+ v) :- (w :+ t) := (u :- w) :+ (v :- t)) P.refl (+ x 0) (+ y 0) ξ η ⟩
  (+ x 0 ℤ.- ξ) ℤ.+ (+ y 0 ℤ.- η) ∎
  where
  open P.≡-Reasoning
  open +-*-Solver
  β = alternating (λ i → b (suc i)) N
  ξ = alternating (λ i → x (suc i)) N
  η = alternating (λ i → y (suc i)) N

------------------------------------------------------------------------
-- Complexes of free modules

record Complex : Set (c ⊔ ℓ) where
  field
    dim : ℕ → ℕ
    d : ∀ i → Matrix (dim (suc i)) (dim i)
    d² : ∀ i → d (suc i) · d i ≋ O
open Complex

homology : (X : Complex) (i : ℕ) → Matrix _ (proj₁ (ker (d X i)))
homology X i = relations (d X (suc i)) (kernel (d X i))

-- Hᵢ(X) is a torsion module: its presentation has full rank.
FiniteLength : Complex → ℕ → Set
FiniteLength X i = rank (S.smith (homology X i)) P.≡ proj₁ (ker (d X i))

χ : Complex → ℕ → ℤ
χ X = alternating (λ i → length (homology X i))

private
  torsion : ∀ X i → FiniteLength X i → Torsion (d X (suc i)) (kernel (d X i))
  torsion X i = rank-torsion {A = d X (suc i)} {kernel (d X i)}

χ-differentials : ∀ X N → (∀ i → i < N → FiniteLength X i) → χ X N P.≡ alternating (λ i → length (d X (suc i))) N
χ-differentials X N fin = alternating-cong N
  (λ i lt → homology-length (d X (suc i)) (d X i) (d² X i) (torsion X i (fin i lt)))

-- If Xᵢ₊₁ = 0, then Hᵢ(X) = 0.
module _ (X : Complex) (i : ℕ) (zero-dim : dim X (suc i) P.≡ 0) where
  private
    through-zero : ∀ {a k n} → n P.≡ 0 → (A : Matrix a n) (B : Matrix k n) → Through A B
    through-zero P.refl A B = O , λ _ ()

    zero-torsion : Torsion (d X (suc i)) (kernel (d X i))
    zero-torsion = 1# , 1≉0 U , through-zero zero-dim (d X (suc i)) (scalar 1# · kernel (d X i))

  zero-finite : FiniteLength X i
  zero-finite = torsion-rank {A = d X (suc i)} {kernel (d X i)} zero-torsion

  zero-length : length (homology X i) P.≡ 0
  zero-length = P.trans (homology-length (d X (suc i)) (d X i) (d² X i) zero-torsion)
    (trivial-length (d X (suc i)) (through-zero zero-dim (d X (suc i)) I))

------------------------------------------------------------------------
-- Short exact sequences

record ShortExact (A B C : Complex) : Set (c ⊔ ℓ) where
  field
    inc : ∀ i → Matrix (dim A i) (dim B i)
    pro : ∀ i → Matrix (dim B i) (dim C i)
    inc-chain : ∀ i → d A i · inc i ≋ inc (suc i) · d B i
    pro-chain : ∀ i → d B i · pro i ≋ pro (suc i) · d C i
    composite : ∀ i → inc i · pro i ≋ O
    injective : ∀ i {q} (V : Matrix q (dim A i)) → V · inc i ≋ O → V ≋ O
    exact : ∀ i {q} (V : Matrix q (dim B i)) → V · pro i ≋ O → Through (inc i) V
    surjective : ∀ i → Through (pro i) I

-- X − Y = 0 gives X = Y, for matrices.
difference : ∀ {m n} {X Y : Matrix m n} → X ⊞ negM Y ≋ O → X ≋ Y
difference e i j = RP.x∙y⁻¹≈ε⇒x≈y _ _ (e i j)
  where import Algebra.Properties.Ring (CommutativeRing.ring R) as RP

module Splitting {A B C : Complex} (Σ : ShortExact A B C) where
  open ShortExact Σ

  module _ (i : ℕ) where
    private
      ι = inc i
      p = pro i

    -- A section s of p, and the retraction r of ι with r·ι = I − p·s.
    s : Matrix (dim C i) (dim B i)
    s = proj₁ (surjective i)
    s-p : s · p ≋ I
    s-p = proj₂ (surjective i)

    private
      rest : (I ⊞ negM (p · s)) · p ≋ O
      rest = ≋-trans (·-distribʳ-⊞ I (negM (p · s)) p) (≋-trans (⊞-cong (·-identityˡ p)
        (≋-trans (negM-· (p · s) p) (λ j k → CommutativeRing.-‿cong R (≋-trans (·-assoc p s p)
          (≋-trans (·-cong {A = p} ≋-refl s-p) (·-identityʳ p)) j k)))) (⊞-neg p))
      retract : Through ι (I ⊞ negM (p · s))
      retract = exact i (I ⊞ negM (p · s)) rest

    r : Matrix (dim B i) (dim A i)
    r = proj₁ retract
    r-ι : r · ι ≋ I ⊞ negM (p · s)
    r-ι = proj₂ retract

    resolve : (r · ι) ⊞ (p · s) ≋ I
    resolve = ≋-trans (⊞-cong {B = p · s} r-ι ≋-refl) (λ j k → trans (+-assoc _ _ _)
      (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _)))
      where open CommutativeRing R

    -- V·r is determined by V·r·ι = V − V·p·s.
    private
      through-r : ∀ {q} (V : Matrix q (dim B i)) → (V · r) · ι ≋ V ⊞ negM ((V · p) · s)
      through-r V = ≋-trans (·-assoc V r ι) (≋-trans (·-cong {A = V} ≋-refl r-ι) (≋-trans (·-distribˡ-⊞ V I (negM (p · s)))
        (⊞-cong (·-identityʳ V) (≋-trans (·-negM V (p · s)) (λ j k → CommutativeRing.-‿cong R (≋-sym (·-assoc V p s) j k))))))

    ι-r : ι · r ≋ I
    ι-r = difference (injective i ((ι · r) ⊞ negM I) (≋-trans (·-distribʳ-⊞ (ι · r) (negM I) ι)
      (≋-trans (⊞-cong same (≋-trans (negM-· I ι) (λ j k → CommutativeRing.-‿cong R (·-identityˡ ι j k)))) (⊞-neg ι))))
      where
      open CommutativeRing R
      import Algebra.Properties.Ring ring as RP
      same : (ι · r) · ι ≋ ι
      same = ≋-trans (through-r ι) (λ j k → trans (+-congˡ (trans (-‿cong
        (trans (·-cong {B = s} (composite i) ≋-refl j k) (zero-· s j k))) RP.-0#≈0#)) (+-identityʳ _))

    s-r : s · r ≋ O
    s-r = injective i (s · r) (≋-trans (through-r s) (≋-trans (⊞-cong {A = s} ≋-refl
      (λ j k → CommutativeRing.-‿cong R (≋-trans (·-cong {B = s} s-p ≋-refl) (·-identityˡ s) j k))) (⊞-neg s)))

    -- The change of basis B ≅ A ⊕ C and its inverse.
    J : Matrix (dim A i ℕ.+ dim C i) (dim B i)
    J = vcat ι s
    J⁻ : Matrix (dim B i) (dim A i ℕ.+ dim C i)
    J⁻ = hcat r p
    J⁻J : J⁻ · J ≋ I
    J⁻J = ≋-trans (hcat-vcat r p ι s) resolve

  -- The component C_{i+1} → A_i of the differential of B.
  φ : ∀ i → Matrix (dim C (suc i)) (dim A i)
  φ i = (s (suc i) · d B i) · r i

  block : ∀ i → Matrix (dim A (suc i) ℕ.+ dim C (suc i)) (dim A i ℕ.+ dim C i)
  block i = lower (d A i) (φ i) (d C i)

  conjugate : ∀ i → J (suc i) · (d B i · J⁻ i) ≋ block i
  conjugate i = ≋-trans (≋-sym (·-assoc (J (suc i)) (d B i) (J⁻ i)))
    (≋-trans (·-cong {B = J⁻ i} (vcat-· (inc (suc i)) (s (suc i)) (d B i)) ≋-refl)
      (≋-trans (vcat-· (inc (suc i) · d B i) (s (suc i) · d B i) (J⁻ i)) (vcat-cong
        (≋-trans (·-hcat (inc (suc i) · d B i) (r i) (pro i)) (hcat-cong upper-left upper-right))
        (≋-trans (·-hcat (s (suc i) · d B i) (r i) (pro i)) (hcat-cong {A = φ i} ≋-refl lower-right)))))
    where
    upper-left : (inc (suc i) · d B i) · r i ≋ d A i
    upper-left = ≋-trans (·-cong {B = r i} (≋-sym (inc-chain i)) ≋-refl) (≋-trans (·-assoc (d A i) (inc i) (r i))
      (≋-trans (·-cong {A = d A i} ≋-refl (ι-r i)) (·-identityʳ (d A i))))
    upper-right : (inc (suc i) · d B i) · pro i ≋ O
    upper-right = ≋-trans (·-cong {B = pro i} (≋-sym (inc-chain i)) ≋-refl) (≋-trans (·-assoc (d A i) (inc i) (pro i))
      (≋-trans (·-cong {A = d A i} ≋-refl (composite i)) (·-zeroʳ (d A i))))
    lower-right : (s (suc i) · d B i) · pro i ≋ d C i
    lower-right = ≋-trans (·-assoc (s (suc i)) (d B i) (pro i)) (≋-trans (·-cong {A = s (suc i)} ≋-refl (pro-chain i))
      (≋-trans (≋-sym (·-assoc (s (suc i)) (pro (suc i)) (d C i)))
        (≋-trans (·-cong {B = d C i} (s-p (suc i)) ≋-refl) (·-identityˡ (d C i)))))

  -- The lower-left block of d² = 0.
  mixed : ∀ i → (φ (suc i) · d A i) ⊞ (d C (suc i) · φ i) ≋ O
  mixed i = ≋-trans (⊞-cong left right) (≋-trans (≋-sym (·-distribˡ-⊞ D ((r′ · inc (suc i)) · F) ((pro (suc i) · s (suc i)) · F)))
    (≋-trans (·-cong {A = D} ≋-refl (≋-trans (≋-sym (·-distribʳ-⊞ (r′ · inc (suc i)) (pro (suc i) · s (suc i)) F))
      (≋-trans (·-cong {B = F} (resolve (suc i)) ≋-refl) (·-identityˡ F)))) vanish))
    where
    r′ = r (suc i)
    D = s (suc (suc i)) · d B (suc i)
    F = d B i · r i
    vanish : D · F ≋ O
    vanish = ≋-trans (·-assoc (s (suc (suc i))) (d B (suc i)) F) (≋-trans (·-cong {A = s (suc (suc i))} ≋-refl
      (≋-trans (≋-sym (·-assoc (d B (suc i)) (d B i) (r i))) (≋-trans (·-cong {B = r i} (d² B i) ≋-refl) (zero-· (r i)))))
      (·-zeroʳ (s (suc (suc i)))))
    dA : d A i ≋ inc (suc i) · F
    dA = ≋-trans (≋-sym (·-identityʳ (d A i))) (≋-trans (·-cong {A = d A i} ≋-refl (≋-sym (ι-r i)))
      (≋-trans (≋-sym (·-assoc (d A i) (inc i) (r i))) (≋-trans (·-cong {B = r i} (inc-chain i) ≋-refl)
        (·-assoc (inc (suc i)) (d B i) (r i)))))
    left : (D · r′) · d A i ≋ D · ((r′ · inc (suc i)) · F)
    left = ≋-trans (·-assoc D r′ (d A i)) (·-cong {A = D} ≋-refl
      (≋-trans (·-cong {A = r′} ≋-refl dA) (≋-sym (·-assoc r′ (inc (suc i)) F))))
    dC : d C (suc i) ≋ D · pro (suc i)
    dC = ≋-trans (≋-sym (·-identityˡ (d C (suc i)))) (≋-trans (·-cong {B = d C (suc i)} (≋-sym (s-p (suc (suc i)))) ≋-refl)
      (≋-trans (·-assoc (s (suc (suc i))) (pro (suc (suc i))) (d C (suc i)))
        (≋-trans (·-cong {A = s (suc (suc i))} ≋-refl (≋-sym (pro-chain (suc i))))
          (≋-sym (·-assoc (s (suc (suc i))) (d B (suc i)) (pro (suc i)))))))
    right : d C (suc i) · φ i ≋ D · ((pro (suc i) · s (suc i)) · F)
    right = ≋-trans (·-cong dC (·-assoc (s (suc i)) (d B i) (r i)))
      (≋-trans (·-assoc D (pro (suc i)) (s (suc i) · F))
        (·-cong {A = D} ≋-refl (≋-sym (·-assoc (pro (suc i)) (s (suc i)) F))))

  block-length : ∀ i → length (block i) P.≡ length (d B i)
  block-length i = base-change {A = block i} {d B i} (J⁻ i) (J i) (J⁻J i) (J (suc i) , conjugate i)
    (J⁻ (suc i) , ≋-trans (·-cong {A = J⁻ (suc i)} ≋-refl (≋-sym (conjugate i)))
      (≋-trans (≋-sym (·-assoc (J⁻ (suc i)) (J (suc i)) (d B i · J⁻ i)))
        (≋-trans (·-cong {B = d B i · J⁻ i} (J⁻J (suc i)) ≋-refl) (·-identityˡ (d B i · J⁻ i)))))

  -- Torsion homology of the block complex gives torsion homology of B.
  block-torsion : ∀ i → Torsion (block (suc i)) (kernel (block i)) → Torsion (d B (suc i)) (kernel (d B i))
  block-torsion i t = e , nz , through-trans {A = d B (suc i)} {block (suc i) · Jᵢ} {scalar e · K}
    (J (suc (suc i)) , ≋-sym (≋-trans (·-cong {B = Jᵢ} (≋-sym (conjugate (suc i))) ≋-refl)
      (≋-trans (·-assoc (J (suc (suc i))) (d B (suc i) · J⁻ (suc i)) Jᵢ) (·-cong {A = J (suc (suc i))} ≋-refl
        (≋-trans (·-assoc (d B (suc i)) (J⁻ (suc i)) Jᵢ) (≋-trans (·-cong {A = d B (suc i)} ≋-refl (J⁻J (suc i)))
          (·-identityʳ (d B (suc i)))))))))
    (through-cong {A = block (suc i) · Jᵢ} {(scalar e · (K · J⁻ (suc i))) · Jᵢ} {scalar e · K}
      (≋-trans (·-assoc (scalar e) (K · J⁻ (suc i)) Jᵢ) (·-cong {A = scalar e} ≋-refl
        (≋-trans (·-assoc K (J⁻ (suc i)) Jᵢ) (≋-trans (·-cong {A = K} ≋-refl (J⁻J (suc i))) (·-identityʳ K)))))
      (through-right {A = block (suc i)} {scalar e · (K · J⁻ (suc i))} Jᵢ u))
    where
    K = kernel (d B i)
    Jᵢ = J (suc i)
    cycles : (K · J⁻ (suc i)) · block i ≋ O
    cycles = ≋-trans (·-cong {A = K · J⁻ (suc i)} ≋-refl (≋-sym (conjugate i)))
      (≋-trans (·-assoc K (J⁻ (suc i)) (Jᵢ · (d B i · J⁻ i))) (≋-trans (·-cong {A = K} ≋-refl
        (≋-trans (≋-sym (·-assoc (J⁻ (suc i)) Jᵢ (d B i · J⁻ i)))
          (≋-trans (·-cong {B = d B i · J⁻ i} (J⁻J (suc i)) ≋-refl) (·-identityˡ (d B i · J⁻ i)))))
        (≋-trans (≋-sym (·-assoc K (d B i) (J⁻ i))) (≋-trans (·-cong {B = J⁻ i} (ker-zero (d B i)) ≋-refl) (zero-· (J⁻ i))))))
    moved = torsion-sub {A = block (suc i)} {kernel (block i)} {K · J⁻ (suc i)} (ker-fact (block i) (K · J⁻ (suc i)) cycles) t
    e = proj₁ moved
    nz = proj₁ (proj₂ moved)
    u = proj₂ (proj₂ moved)

------------------------------------------------------------------------
-- Additivity

private
  no-columns : ∀ {a k n} → n P.≡ 0 → (X : Matrix a n) (Y : Matrix k n) → Through X Y
  no-columns P.refl X Y = O , λ _ ()

  no-inner : ∀ {a k n m} → m P.≡ 0 → (A : Matrix a n) (X : Matrix k m) (Y : Matrix m n) → Through A (X · Y)
  no-inner P.refl A X Y = O , zero-· A

  zero-image : ∀ {a₊ a c₊ c} (α : Matrix a₊ a) (φ : Matrix c₊ a) (γ : Matrix c₊ c) →
    Through α (kernel γ · φ) → length (image α φ γ) P.≡ 0
  zero-image α φ γ t = trivial-length (image α φ γ) (Relative.lift wk α (kernel γ · φ) I
    (through-cong {A = α} {kernel γ · φ} {I · (kernel γ · φ)} (≋-sym (·-identityˡ (kernel γ · φ))) t))

module _ {A B C : Complex} (Σ : ShortExact A B C) (N : ℕ)
  (bottom : dim A 0 P.≡ 0) (top : dim C (suc N) P.≡ 0)
  (finA : ∀ i → i < N → FiniteLength A i) (finC : ∀ i → i < N → FiniteLength C i)
  where
  open Splitting Σ

  private
    image-torsion : ∀ i → i < N → Torsion (d A i) (kernel (d C i) · φ i)
    image-torsion zero _ = 1# , 1≉0 U , no-columns bottom (d A 0) (scalar 1# · (kernel (d C 0) · φ 0))
    image-torsion (suc i) lt = connecting-torsion {α₊ = d A (suc i)} {φ (suc i)} {d C (suc i)} {d A i} {φ i} (mixed i)
      (torsion A i (finA i (NP.<-trans (NP.n<1+n i) lt)))

    c# : ℕ → ℕ
    c# i = length (image (d A i) (φ i) (d C i))

    block-homology : ∀ i → i < N → Torsion (d B (suc i)) (kernel (d B i))
    block-homology i lt = block-torsion i (middle-torsion {α₊ = d A (suc i)} {φ (suc i)} {d C (suc i)} {d A i} {φ i} {d C i}
      (d² A i) (d² C i) (mixed i) (torsion A i (finA i lt)) (torsion C i (finC i lt)) (image-torsion i lt))

    H-length : ∀ X i → Torsion (d X (suc i)) (kernel (d X i)) → length (homology X i) P.≡ length (d X (suc i))
    H-length X i = homology-length (d X (suc i)) (d X i) (d² X i)

    in-degree : ∀ i → i < N → length (homology B i) ℕ.+ (c# (suc i) ℕ.+ c# i) P.≡ length (homology A i) ℕ.+ length (homology C i)
    in-degree i lt = P.trans (P.cong (ℕ._+ (c# (suc i) ℕ.+ c# i))
        (P.trans (H-length B i (block-homology i lt)) (P.sym (block-length (suc i)))))
      (P.trans (degree {α₊ = d A (suc i)} {φ (suc i)} {d C (suc i)} {d A i} {φ i} {d C i}
          (d² A i) (d² C i) (mixed i) (torsion A i (finA i lt)) (torsion C i (finC i lt)) (image-torsion i lt))
        (P.sym (P.cong₂ ℕ._+_ (H-length A i (torsion A i (finA i lt))) (H-length C i (torsion C i (finC i lt))))))

  finite : ∀ i → i < N → FiniteLength B i
  finite i lt = torsion-rank {A = d B (suc i)} {kernel (d B i)} (block-homology i lt)

  additive : χ B N P.≡ χ A N ℤ.+ χ C N
  additive = P.trans (P.sym (P.trans (P.cong (λ z → χ B N ℤ.+ + z) c₀) (ZP.+-identityʳ (χ B N))))
    (telescope (λ i → length (homology B i)) c# (λ i → length (homology A i)) (λ i → length (homology C i)) N in-degree cN)
    where
    c₀ : c# 0 P.≡ 0
    c₀ = zero-image (d A 0) (φ 0) (d C 0) (no-columns bottom (d A 0) (kernel (d C 0) · φ 0))
    cN : c# N P.≡ 0
    cN = zero-image (d A N) (φ N) (d C N) (no-inner top (d A N) (kernel (d C N)) (φ N))
