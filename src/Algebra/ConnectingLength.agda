{-# OPTIONS --safe --without-K #-}
-- One degree of the long exact homology sequence, in lengths.
--
-- A complex B with a subcomplex A and quotient C, all free, has block-triangular differentials
--   β₊ = [α₊ 0 ; φ₊ γ₊] ,  β = [α 0 ; φ γ] ,   with α₊·α = 0, γ₊·γ = 0 and φ₊·α + γ₊·φ = 0,
-- and φ induces the connecting map ker γ → coker α. Write c(α, φ, γ) for the length of its image
--   (ker γ·φ + row α)/row α.
-- `degree`: if H(A) = ker α/row α₊ and H(C) = ker γ/row γ₊ are torsion, and the image of ker γ in coker α is torsion, then
--   ℓ(β₊) + (c(α₊, φ₊, γ₊) + c(α, φ, γ)) = ℓ(α₊) + ℓ(γ₊).
-- `middle-torsion`: then H(B) = ker β/row β₊ is torsion as well.
-- By `HomologyLength.homology-length` the three lengths are those of H(B), H(A) and H(C).
--
-- Proof. Each line below is one use of `HomologyLength.split`; ñ is a lift of N to ker β.
--   ℓ(α₊) = c₊ + ℓ(H(A)/im δ₊)                     ℓ(β₊) = ℓ(H(A)/im δ₊) + ℓ(M) ,  M = [β₊ ; ker α 0]
--   ℓ(γ₊) = ℓ(ker δ) + c ,  ker δ = row N/row γ₊      ℓ(M) = ℓ(row ñ + row M/row M) = ℓ(ker δ).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §9; Ch. XX, §2, Theorem 2.1.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Freyd.Kernel
import Algebra.UniformizerValuation
module Algebra.ConnectingLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (wk : Freyd.Kernel.WeakKernel R)
  (U : Algebra.UniformizerValuation.Uniformizer R)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (splitAt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (∃₂; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
import Algebra.Properties.Ring ring as RP
open import Matrix.Base semiring
open import Matrix.BlockCat semiring
  using (vcat; hcat; vcat-·; hcat-vcat; ·-hcat; hcat-cong; hcat-⊞; hcat-eta; hcat-left; hcat-right)
open import Matrix.RowSpanOrder R
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ⊞-comm; ·-distribʳ-⊞)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.Kernel R using (colL; colR; split-product)
open import Freyd.RelativeImage R using (Through; module Relative)
open Freyd.Kernel.WeakKernel wk using (ker-zero; ker-fact)
open import Algebra.HomologyLength R E M wk U

private variable a a₊ a₋ k m n p q : ℕ

------------------------------------------------------------------------
-- Rows of a block-lower-triangular matrix

lower : ∀ {a₊ a c₊ c} → Matrix a₊ a → Matrix c₊ a → Matrix c₊ c → Matrix (a₊ ℕ.+ c₊) (a ℕ.+ c)
lower α φ γ = vcat (hcat α O) (hcat φ γ)

private
  ⊞-O : (A : Matrix m n) → A ⊞ O ≋ A
  ⊞-O A i j = +-identityʳ _

  O-⊞ : (A : Matrix m n) → O ⊞ A ≋ A
  O-⊞ A i j = +-identityˡ _

  neg-⊞ : (A : Matrix m n) → negM A ⊞ A ≋ O
  neg-⊞ A i j = -‿inverseˡ _

  -- X + Y = 0 gives X = −Y.
  opposite : {X Y : Matrix m n} → X ⊞ Y ≋ O → X ≋ negM Y
  opposite e i j = RP.+-inverseˡ-unique _ _ (e i j)

vcat-O : {A : Matrix m n} {B : Matrix p n} → A ≋ O → B ≋ O → vcat A B ≋ O
vcat-O {m} e f i j with splitAt m i
... | inj₁ x = e x j
... | inj₂ y = f y j

hcat-O : hcat (O {m} {p}) (O {m} {q}) ≋ O
hcat-O {p = p} i j with splitAt p j
... | inj₁ _ = refl
... | inj₂ _ = refl

module Rows {a₊ a c₊ c} (α : Matrix a₊ a) (φ : Matrix c₊ a) (γ : Matrix c₊ c) where

  -- [S T]·[α 0 ; φ γ] = [S·α + T·φ  T·γ].
  row : ∀ {q} (S : Matrix q a₊) (T : Matrix q c₊) → hcat S T · lower α φ γ ≋ hcat ((S · α) ⊞ (T · φ)) (T · γ)
  row S T = ≋-trans (hcat-vcat S T (hcat α O) (hcat φ γ))
    (≋-trans (⊞-cong (·-hcat S α O) (·-hcat T φ γ))
      (≋-trans (hcat-⊞ (S · α) (T · φ) (S · O) (T · γ)) (hcat-cong {A = (S · α) ⊞ (T · φ)} ≋-refl
        (≋-trans (⊞-cong {B = T · γ} (·-zeroʳ S) ≋-refl) (O-⊞ (T · γ))))))

  intro : ∀ {q} {X : Matrix q a} {Y : Matrix q c} (S : Matrix q a₊) (T : Matrix q c₊) →
    (S · α) ⊞ (T · φ) ≋ X → T · γ ≋ Y → Through (lower α φ γ) (hcat X Y)
  intro S T e f = hcat S T , ≋-trans (row S T) (hcat-cong e f)

  elim : ∀ {q} {X : Matrix q a} {Y : Matrix q c} → Through (lower α φ γ) (hcat X Y) →
    ∃₂ λ (S : Matrix q a₊) (T : Matrix q c₊) → ((S · α) ⊞ (T · φ) ≋ X) × (T · γ ≋ Y)
  elim {X = X} {Y} (V , e) = colL V , colR {p = a₊} V ,
    hcat-left {A = (colL V · α) ⊞ (colR {p = a₊} V · φ)} {X} {colR {p = a₊} V · γ} {Y} both ,
    hcat-right {A = (colL V · α) ⊞ (colR {p = a₊} V · φ)} {X} {colR {p = a₊} V · γ} {Y} both
    where
    both : hcat ((colL V · α) ⊞ (colR {p = a₊} V · φ)) (colR {p = a₊} V · γ) ≋ hcat X Y
    both = ≋-trans (≋-sym (row (colL V) (colR {p = a₊} V)))
      (≋-trans (·-cong {B = lower α φ γ} (≋-sym (hcat-eta a₊ c₊ V)) ≋-refl) e)

  row-zero : ∀ {q} (S : Matrix q a₊) (T : Matrix q c₊) → (S · α) ⊞ (T · φ) ≋ O → T · γ ≋ O → hcat S T · lower α φ γ ≋ O
  row-zero S T e f = ≋-trans (row S T) (≋-trans (hcat-cong e f) (hcat-O {p = a} {c}))

  -- [X Y]·[α 0 ; φ γ] = 0 read off by blocks.
  kernel-blocks : ∀ {q} (V : Matrix q (a₊ ℕ.+ c₊)) → V · lower α φ γ ≋ O →
    ((colL V · α) ⊞ (colR {p = a₊} V · φ) ≋ O) × (colR {p = a₊} V · γ ≋ O)
  kernel-blocks V e = hcat-left {A = (colL V · α) ⊞ (colR {p = a₊} V · φ)} {O} {colR {p = a₊} V · γ} {O} both ,
    hcat-right {A = (colL V · α) ⊞ (colR {p = a₊} V · φ)} {O} {colR {p = a₊} V · γ} {O} both
    where
    both : hcat ((colL V · α) ⊞ (colR {p = a₊} V · φ)) (colR {p = a₊} V · γ) ≋ hcat (O {_} {a}) (O {_} {c})
    both = ≋-trans (≋-sym (row (colL V) (colR {p = a₊} V)))
      (≋-trans (·-cong {B = lower α φ γ} (≋-sym (hcat-eta a₊ c₊ V)) ≋-refl) (≋-trans e (≋-sym (hcat-O {p = a} {c}))))

-- [α₊ 0 ; φ₊ γ₊]·[α 0 ; φ γ] = 0, from its three blocks.
lower-square : ∀ {a₊ a a₋ c₊ c c₋} (α₊ : Matrix a₊ a) (φ₊ : Matrix c₊ a) (γ₊ : Matrix c₊ c)
  (α : Matrix a a₋) (φ : Matrix c a₋) (γ : Matrix c c₋) →
  α₊ · α ≋ O → γ₊ · γ ≋ O → (φ₊ · α) ⊞ (γ₊ · φ) ≋ O → lower α₊ φ₊ γ₊ · lower α φ γ ≋ O
lower-square α₊ φ₊ γ₊ α φ γ αα γγ mixed = ≋-trans (vcat-· (hcat α₊ O) (hcat φ₊ γ₊) (lower α φ γ)) (vcat-O
  (β.row-zero α₊ O (≋-trans (⊞-cong αα (zero-· φ)) (⊞-O O)) (zero-· γ)) (β.row-zero φ₊ γ₊ mixed γγ))
  where module β = Rows α φ γ

-- The relations and the length of the image of ker γ → coker α.
image : ∀ {a₊ a c₊ c} (α : Matrix a₊ a) (φ : Matrix c₊ a) (γ : Matrix c₊ c) → Matrix _ _
image α φ γ = relations α (kernel γ · φ)

-- One degree up, the image of the connecting map consists of cycles of A, so it is torsion if H(A) is.
module _ {a₊ a a₋ c₊ c : ℕ} {α₊ : Matrix a₊ a} {φ₊ : Matrix c₊ a} {γ₊ : Matrix c₊ c} {α : Matrix a a₋} {φ : Matrix c a₋}
  (mixed : (φ₊ · α) ⊞ (γ₊ · φ) ≋ O) where

  connecting-cycles : (kernel γ₊ · φ₊) · α ≋ O
  connecting-cycles = ≋-trans (·-assoc K₊ φ₊ α) (≋-trans (·-cong {A = K₊} ≋-refl (opposite mixed))
    (≋-trans (·-negM K₊ (γ₊ · φ)) (λ i j → trans (-‿cong (zero i j)) RP.-0#≈0#)))
    where
    K₊ = kernel γ₊
    zero : K₊ · (γ₊ · φ) ≋ O
    zero = ≋-trans (≋-sym (·-assoc K₊ γ₊ φ)) (≋-trans (·-cong {B = φ} (ker-zero γ₊) ≋-refl) (zero-· φ))

  connecting-torsion : Torsion α₊ (kernel α) → Torsion α₊ (kernel γ₊ · φ₊)
  connecting-torsion = torsion-sub {A = α₊} {kernel α} {kernel γ₊ · φ₊} (ker-fact α (kernel γ₊ · φ₊) connecting-cycles)

------------------------------------------------------------------------
-- The identity

module _ {a₊ a a₋ c₊ c c₋ : ℕ}
  {α₊ : Matrix a₊ a} {φ₊ : Matrix c₊ a} {γ₊ : Matrix c₊ c}
  {α : Matrix a a₋} {φ : Matrix c a₋} {γ : Matrix c c₋}
  (αα : α₊ · α ≋ O) (γγ : γ₊ · γ ≋ O) (mixed : (φ₊ · α) ⊞ (γ₊ · φ) ≋ O)
  (A-torsion : Torsion α₊ (kernel α)) (C-torsion : Torsion γ₊ (kernel γ)) (δ-torsion : Torsion α (kernel γ · φ))
  where

  private
    β₊ = lower α₊ φ₊ γ₊
    β = lower α φ γ
    module β₊ = Rows α₊ φ₊ γ₊
    module β = Rows α φ γ
    KA = kernel α
    K₊ = kernel γ₊
    KC = kernel γ

    e₁ : Matrix _ (a ℕ.+ c)
    e₁ = hcat KA O
    Y₁ = vcat α₊ (K₊ · φ₊)
    top₁ : Through Y₁ α₊
    top₁ = through-top {A = Y₁} {α₊} {K₊ · φ₊} through-refl
    bottom₁ : Through Y₁ (K₊ · φ₊)
    bottom₁ = through-bottom {A = Y₁} {α₊} {K₊ · φ₊} through-refl

    lands : (K₊ · φ₊) · α ≋ O
    lands = connecting-cycles {α₊ = α₊} {φ₊} {γ₊} {α} {φ} mixed

    first : length α₊ P.≡ length (image α₊ φ₊ γ₊) ℕ.+ length Y₁
    first = split α₊ (K₊ · φ₊) (connecting-torsion {α₊ = α₊} {φ₊} {γ₊} {α} {φ} mixed A-torsion)

    -- Relations of ker α modulo β₊ and modulo Y₁ agree.
    down : ∀ {q} (V : Matrix q _) → Through β₊ (V · e₁) → Through Y₁ (V · KA)
    down V t with β₊.elim {X = V · KA} {V · O} (through-cong {A = β₊} {V · e₁} {hcat (V · KA) (V · O)} (·-hcat V KA O) t)
    ... | S , T , e , f with ker-fact γ₊ T (≋-trans f (·-zeroʳ V))
    ... | L , g = through-cong {A = Y₁} {(S · α₊) ⊞ (T · φ₊)} {V · KA} e
      (through-⊞ {A = Y₁} {S · α₊} {T · φ₊} (through-left {A = Y₁} {α₊} S top₁)
        (through-cong {A = Y₁} {L · (K₊ · φ₊)} {T · φ₊}
          (≋-trans (≋-sym (·-assoc L K₊ φ₊)) (·-cong {B = φ₊} g ≋-refl)) (through-left {A = Y₁} {K₊ · φ₊} L bottom₁)))

    up : ∀ {q} (V : Matrix q _) → Through Y₁ (V · KA) → Through β₊ (V · e₁)
    up V (W , e) = through-cong {A = β₊} {hcat (V · KA) (V · O)} {V · e₁} (≋-sym (·-hcat V KA O))
      (β₊.intro S (L · K₊)
        (≋-trans (⊞-cong {A = S · α₊} ≋-refl (·-assoc L K₊ φ₊)) (≋-trans (≋-sym (split-product W α₊ (K₊ · φ₊))) e))
        (≋-trans (·-assoc L K₊ γ₊) (≋-trans (·-cong {A = L} ≋-refl (ker-zero γ₊))
          (≋-trans (·-zeroʳ L) (≋-sym (·-zeroʳ V))))))
      where
      S = colL W
      L = colR {p = a₊} W

    Y₁-torsion : Torsion Y₁ KA
    Y₁-torsion = proj₁ A-torsion , proj₁ (proj₂ A-torsion) ,
      through-trans {A = Y₁} {α₊} {scalar (proj₁ A-torsion) · KA} top₁ (proj₂ (proj₂ A-torsion))
    e₁-torsion : Torsion β₊ e₁
    e₁-torsion = proj₁ A-torsion , proj₁ (proj₂ A-torsion) , up (scalar (proj₁ A-torsion)) (proj₂ (proj₂ Y₁-torsion))

    B₁ = vcat β₊ e₁
    second : length β₊ P.≡ length (relations Y₁ KA) ℕ.+ length B₁
    second = P.trans (split β₊ e₁ e₁-torsion) (P.cong (ℕ._+ length B₁) (relations-length {A = β₊} {e₁} {Y₁} {KA} down up))

    third : length Y₁ P.≡ length (relations Y₁ KA)
    third = P.trans (split Y₁ KA Y₁-torsion) (P.trans (P.cong (length (relations Y₁ KA) ℕ.+_)
      (kernel-span-length (vcat Y₁ KA) α
        (≋-trans (vcat-· Y₁ KA α) (vcat-O (≋-trans (vcat-· α₊ (K₊ · φ₊) α) (vcat-O αα lands)) (ker-zero α)))
        (through-bottom {A = vcat Y₁ KA} {Y₁} {KA} through-refl))) (NP.+-identityʳ _))

    -- The kernel of the connecting map, by the rows N of ker γ whose image is in row α.
    D = image α φ γ
    N = D · KC
    module δ = Relative wk α (KC · φ)

    in-D : ∀ {q} (L : Matrix q _) → Through α ((L · KC) · φ) → Through D L
    in-D L t = δ.lift L (through-cong {A = α} {(L · KC) · φ} {L · (KC · φ)} (·-assoc L KC φ) t)

    lifted : Through α (N · φ)
    lifted = through-cong {A = α} {D · (KC · φ)} {N · φ} (≋-sym (·-assoc D KC φ)) (δ.realize D through-refl)

    KC-torsion : Torsion N KC
    KC-torsion = proj₁ δ-torsion , proj₁ (proj₂ δ-torsion) ,
      through-right {A = D} {scalar (proj₁ δ-torsion)} KC (δ.lift (scalar (proj₁ δ-torsion)) (proj₂ (proj₂ δ-torsion)))
    N-torsion : Torsion γ₊ N
    N-torsion = torsion-sub {A = γ₊} {KC} {N} (D , ≋-refl) C-torsion

    N-γ : N · γ ≋ O
    N-γ = ≋-trans (·-assoc D KC γ) (≋-trans (·-cong {A = D} ≋-refl (ker-zero γ)) (·-zeroʳ D))

    N-length : length N P.≡ length D
    N-length = P.trans (split N KC KC-torsion) (P.trans (P.cong₂ ℕ._+_
      (length-span {A = relations N KC} {D} (Relative.lift wk N KC D through-refl) back)
      (kernel-span-length (vcat N KC) γ (≋-trans (vcat-· N KC γ) (vcat-O N-γ (ker-zero γ)))
        (through-bottom {A = vcat N KC} {N} {KC} through-refl))) (NP.+-identityʳ _))
      where
      back : Through D (relations N KC)
      back = in-D (relations N KC) (through-trans {A = α} {N · φ} {(relations N KC · KC) · φ} lifted
        (through-right {A = N} {relations N KC · KC} φ (Relative.realize wk N KC (relations N KC) through-refl)))

    fourth : length γ₊ P.≡ length (relations γ₊ N) ℕ.+ length D
    fourth = P.trans (split γ₊ N N-torsion) (P.cong (length (relations γ₊ N) ℕ.+_)
      (P.trans (length-span {A = vcat γ₊ N} {N} (through-bottom {A = vcat γ₊ N} {γ₊} {N} through-refl)
        (through-vcat {A = N} {γ₊} {N} γ₊-in through-refl)) N-length))
      where
      L = proj₁ (ker-fact γ γ₊ γγ)
      LK : L · KC ≋ γ₊
      LK = proj₂ (ker-fact γ γ₊ γγ)
      γ₊-in : Through N γ₊
      γ₊-in = through-cong {A = N} {L · KC} {γ₊} LK (through-right {A = D} {L} KC (in-D L
        (through-cong {A = α} {negM (φ₊ · α)} {(L · KC) · φ}
          (≋-trans (≋-sym (opposite (≋-trans (⊞-comm (γ₊ · φ) (φ₊ · α)) mixed))) (·-cong {B = φ} (≋-sym LK) ≋-refl))
          (through-neg {A = α} {φ₊ · α} (φ₊ , ≋-refl)))))

    -- The lift ñ = [−W N] of N to ker β, where W·α = N·φ.
    W = proj₁ lifted
    Wα : W · α ≋ N · φ
    Wα = proj₂ lifted
    ñ : Matrix _ (a ℕ.+ c)
    ñ = hcat (negM W) N

    pure : ∀ {q} (X : Matrix q a) → X · α ≋ O → Through B₁ (hcat X O)
    pure X z with ker-fact α X z
    ... | L , g = through-cong {A = B₁} {L · e₁} {hcat X O} (≋-trans (·-hcat L KA O) (hcat-cong g (·-zeroʳ L)))
      (through-left {A = B₁} {e₁} L (through-bottom {A = B₁} {β₊} {e₁} through-refl))

    project : ∀ {q} (V : Matrix q _) → Through B₁ (V · ñ) → Through γ₊ (V · N)
    project V (X , e) = colR {p = a₊} (colL X) ,
      hcat-right {A = _} {V · negM W} {T · γ₊} {V · N} (≋-trans (≋-sym blocks) (≋-trans e (·-hcat V (negM W) N)))
      where
      S = colL (colL X)
      T = colR {p = a₊} (colL X)
      L = colR {p = a₊ ℕ.+ c₊} X
      blocks : X · B₁ ≋ hcat (((S · α₊) ⊞ (T · φ₊)) ⊞ (L · KA)) (T · γ₊)
      blocks = ≋-trans (split-product X β₊ e₁) (≋-trans (⊞-cong
          (≋-trans (·-cong {B = β₊} (hcat-eta a₊ c₊ (colL X)) ≋-refl) (β₊.row S T)) (·-hcat L KA O))
        (≋-trans (hcat-⊞ ((S · α₊) ⊞ (T · φ₊)) (L · KA) (T · γ₊) (L · O))
          (hcat-cong {A = ((S · α₊) ⊞ (T · φ₊)) ⊞ (L · KA)} ≋-refl
            (≋-trans (⊞-cong {A = T · γ₊} ≋-refl (·-zeroʳ L)) (⊞-O (T · γ₊))))))

    raise : ∀ {q} (V : Matrix q _) → Through γ₊ (V · N) → Through B₁ (V · ñ)
    raise V (T , e) = through-cong {A = B₁} {hcat X O ⊞ (T · hcat φ₊ γ₊)} {V · ñ} sum-blocks
      (through-⊞ {A = B₁} {hcat X O} {T · hcat φ₊ γ₊} (pure X X-zero)
        (through-left {A = B₁} {hcat φ₊ γ₊} T (through-bottom {A = B₁} {hcat α₊ O} {hcat φ₊ γ₊}
          (through-top {A = B₁} {β₊} {e₁} through-refl))))
      where
      X = (V · negM W) ⊞ negM (T · φ₊)
      sum-blocks : hcat X O ⊞ (T · hcat φ₊ γ₊) ≋ V · ñ
      sum-blocks = ≋-trans (⊞-cong {A = hcat X O} ≋-refl (·-hcat T φ₊ γ₊))
        (≋-trans (hcat-⊞ X (T · φ₊) O (T · γ₊)) (≋-trans (hcat-cong
          (λ i j → trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _)))
          (≋-trans (O-⊞ (T · γ₊)) e)) (≋-sym (·-hcat V (negM W) N))))
      left : (V · negM W) · α ≋ negM ((V · N) · φ)
      left = ≋-trans (·-assoc V (negM W) α) (≋-trans (·-cong {A = V} ≋-refl
        (≋-trans (negM-· W α) (λ i j → -‿cong (Wα i j)))) (≋-trans (·-negM V (N · φ))
          (λ i j → -‿cong (sym (·-assoc V N φ i j)))))
      right : negM (T · φ₊) · α ≋ (V · N) · φ
      right = ≋-trans (negM-· (T · φ₊) α) (≋-trans (λ i j → -‿cong (·-assoc T φ₊ α i j))
        (≋-trans (≋-sym (·-negM T (φ₊ · α)))
          (≋-trans (·-cong {A = T} ≋-refl (≋-sym (opposite (≋-trans (⊞-comm (γ₊ · φ) (φ₊ · α)) mixed))))
            (≋-trans (≋-sym (·-assoc T γ₊ φ)) (·-cong {B = φ} e ≋-refl)))))
      X-zero : X · α ≋ O
      X-zero = ≋-trans (·-distribʳ-⊞ (V · negM W) (negM (T · φ₊)) α) (≋-trans (⊞-cong left right) (neg-⊞ ((V · N) · φ)))

    ñ-torsion : Torsion B₁ ñ
    ñ-torsion = proj₁ N-torsion , proj₁ (proj₂ N-torsion) , raise (scalar (proj₁ N-torsion)) (proj₂ (proj₂ N-torsion))

    ñ-kernel : vcat B₁ ñ · β ≋ O
    ñ-kernel = ≋-trans (vcat-· B₁ ñ β) (vcat-O (≋-trans (vcat-· β₊ e₁ β) (vcat-O β₊β
        (β.row-zero KA O (≋-trans (⊞-cong (ker-zero α) (zero-· φ)) (⊞-O O)) (zero-· γ))))
      (β.row-zero (negM W) N (≋-trans (⊞-cong {B = N · φ} (≋-trans (negM-· W α) (λ i j → -‿cong (Wα i j))) ≋-refl)
        (neg-⊞ (N · φ))) N-γ))
      where
      β₊β : β₊ · β ≋ O
      β₊β = lower-square α₊ φ₊ γ₊ α φ γ αα γγ mixed

    ñ-spans : Through (vcat B₁ ñ) (kernel β)
    ñ-spans = through-cong {A = vcat B₁ ñ} {(V · ñ) ⊞ hcat X′ O} {kernel β} joined
      (through-⊞ {A = vcat B₁ ñ} {V · ñ} {hcat X′ O}
        (through-left {A = vcat B₁ ñ} {ñ} V (through-bottom {A = vcat B₁ ñ} {B₁} {ñ} through-refl))
        (through-trans {A = vcat B₁ ñ} {B₁} {hcat X′ O} (through-top {A = vcat B₁ ñ} {B₁} {ñ} through-refl) (pure X′ X′-zero)))
      where
      X = colL (kernel β)
      Y = colR {p = a} (kernel β)
      blocks = β.kernel-blocks (kernel β) (ker-zero β)
      L = proj₁ (ker-fact γ Y (proj₂ blocks))
      LK : L · KC ≋ Y
      LK = proj₂ (ker-fact γ Y (proj₂ blocks))
      L-in : Through D L
      L-in = in-D L (through-cong {A = α} {negM (X · α)} {(L · KC) · φ}
        (≋-trans (≋-sym (opposite (≋-trans (⊞-comm (Y · φ) (X · α)) (proj₁ blocks)))) (·-cong {B = φ} (≋-sym LK) ≋-refl))
        (through-neg {A = α} {X · α} (X , ≋-refl)))
      V = proj₁ L-in
      VN : V · N ≋ Y
      VN = ≋-trans (≋-sym (·-assoc V D KC)) (≋-trans (·-cong {B = KC} (proj₂ L-in) ≋-refl) LK)
      X′ = X ⊞ (V · W)
      X′-zero : X′ · α ≋ O
      X′-zero = ≋-trans (·-distribʳ-⊞ X (V · W) α) (≋-trans (⊞-cong {A = X · α} ≋-refl
        (≋-trans (·-assoc V W α) (≋-trans (·-cong {A = V} ≋-refl Wα) (≋-trans (≋-sym (·-assoc V N φ))
          (·-cong {B = φ} VN ≋-refl))))) (proj₁ blocks))
      cancel : (V · negM W) ⊞ X′ ≋ X
      cancel i j = trans (+-congʳ (·-negM V W i j)) (trans (+-congˡ (+-comm _ _))
        (trans (sym (+-assoc _ _ _)) (trans (+-congʳ (-‿inverseˡ _)) (+-identityˡ _))))
      joined : (V · ñ) ⊞ hcat X′ O ≋ kernel β
      joined = ≋-trans (⊞-cong {B = hcat X′ O} (·-hcat V (negM W) N) ≋-refl)
        (≋-trans (hcat-⊞ (V · negM W) X′ (V · N) O) (≋-trans (hcat-cong cancel (≋-trans (⊞-O (V · N)) VN))
          (≋-sym (hcat-eta a c (kernel β)))))

    fifth : length B₁ P.≡ length (relations γ₊ N)
    fifth = P.trans (split B₁ ñ ñ-torsion) (P.trans (P.cong₂ ℕ._+_
      (relations-length {A = B₁} {ñ} {γ₊} {N} project raise) (kernel-span-length (vcat B₁ ñ) β ñ-kernel ñ-spans))
      (NP.+-identityʳ _))

  middle-torsion : Torsion (lower α₊ φ₊ γ₊) (kernel (lower α φ γ))
  middle-torsion = torsion-trans {A = β₊} {e₁} {kernel β} e₁-torsion
    (torsion-trans {A = B₁} {ñ} {kernel β} ñ-torsion
      (1# , (λ z → 1≉0 U z) , through-left {A = vcat B₁ ñ} {kernel β} (scalar 1#) ñ-spans))
    where open import Algebra.TorsionLength R E M using (1≉0)

  degree : length (lower α₊ φ₊ γ₊) ℕ.+ (length (image α₊ φ₊ γ₊) ℕ.+ length (image α φ γ)) P.≡ length α₊ ℕ.+ length γ₊
  degree = arithmetic (length (image α₊ φ₊ γ₊)) (length D) (length (relations Y₁ KA)) (length (relations γ₊ N))
    (P.trans second (P.cong (length (relations Y₁ KA) ℕ.+_) fifth))
    (P.trans first (P.cong (length (image α₊ φ₊ γ₊) ℕ.+_) third)) fourth
    where
    arithmetic : ∀ {x y z} c₊ d r s → x P.≡ r ℕ.+ s → y P.≡ c₊ ℕ.+ r → z P.≡ s ℕ.+ d →
      x ℕ.+ (c₊ ℕ.+ d) P.≡ y ℕ.+ z
    arithmetic c₊ d r s P.refl P.refl P.refl = P.trans (P.sym (NP.+-assoc (r ℕ.+ s) c₊ d))
      (P.trans (P.cong (ℕ._+ d) (P.trans (NP.+-comm (r ℕ.+ s) c₊) (P.sym (NP.+-assoc c₊ r s))))
        (NP.+-assoc (c₊ ℕ.+ r) s d))
