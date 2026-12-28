{-# OPTIONS --safe --without-K #-}
-- Block-wise spans of the greedy flush.
--
-- Setting (Chen–Yuan, arXiv:2611.28474v2, Lemma 3.4, as reported; cf. Arithmetic.RelativeFactorization). Linear maps
-- Mᵢ : V → A, i : Fin n, with rows (qᵢₛ, zᵢₛ, Pᵢₛ), s < rᵢ, and a relative factorization
--     Mᵢ v = Σₛ qᵢₛ(v)·Pᵢₛ + e(v),   e(v) ∈ Span{ M_j x : j < i }.
-- The greedy run (Arithmetic.GreedyIterate) ends with a biorthogonal system (qᵢₛ, wᵢₛ) for each block, with wᵢₛ in the span of
-- the first rᵢ columns u₀,…,u_{rᵢ−1}.
--
-- Result (`flushed-spans`). Every Mᵢ v lies in the span of the flushed columns { Mⱼ u_t : t < rⱼ }.
-- Proof, by strong induction on i. Evaluating the factorization at the dual vector wᵢₛ gives Mᵢ wᵢₛ = Pᵢₛ + e (`col-at`,
-- because qᵢₛ′(wᵢₛ) = δ). So Pᵢₛ = Mᵢ wᵢₛ − e. Here Mᵢ wᵢₛ ∈ Span{ Mᵢ u_t : t < rᵢ } by linearity, and e is in the
-- span of the flushed columns of earlier blocks by induction. Hence every Pᵢₛ is in the span, and so is Mᵢ v.
-- No rank count and no counting of field elements is used here: the size hypothesis enters only in the greedy run.
--
-- Invertibility (`columns-complete`). If the functionals of a block separate points (for the b coordinate functionals
-- of K^b, qₛ x = qₛ y for all s implies x = y) and the block has rᵢ rows, the b columns it used span V.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ; _⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyFlushSpan {c ℓ ℓm ℓa} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (A : LeftModule (CommutativeRing.ring R) 0ℓ ℓa)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
private module Am = LeftModule A
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Arithmetic.BiorthogonalExtension R V inv
import Arithmetic.FlushState R V inv as FV
import Arithmetic.FlushState R A inv as FA
import Arithmetic.FlushSpan R V inv as FS
import Arithmetic.GreedyIterate R V _≟_ inv 1≢0 S ι Am.Carrierᴹ as GI
open GI using (Row; fn; shape; Blocks; Mem; canon)

-- Σ qₛ(v)·Pₛ over the rows of a list of pairs (q, P).
sumC : List (Fun × Am.Carrierᴹ) → Vec → Am.Carrierᴹ
sumC [] v = Am.0ᴹ
sumC ((q , P) ∷ L) v = q v Am.*ₗ P Am.+ᴹ sumC L v

-- The same over rows (q, w, P).
sumR : List Row → Vec → Am.Carrierᴹ
sumR [] v = Am.0ᴹ
sumR ((q , _ , P) ∷ T) v = q v Am.*ₗ P Am.+ᴹ sumR T v

sumR-shape : ∀ T v → sumR T v ≡ sumC (shape T) v
sumR-shape [] v = ≡.refl
sumR-shape ((q , _ , P) ∷ T) v = ≡.cong (q v Am.*ₗ P Am.+ᴹ_) (sumR-shape T v)

-- The functionals of a list of rows against the pairs of `fn`.
fn-All : ∀ {a} {Q : Fun → Vec → Set a} T → All (λ p → Q (proj₁ p) (proj₂ p)) (fn T) →
         All (λ t → Q (proj₁ t) (proj₁ (proj₂ t))) T
fn-All [] [] = []
fn-All (_ ∷ T) (e ∷ es) = e ∷ fn-All T es

fn⇒shape : ∀ {a} {Q : Fun → Set a} T → All (λ p → Q (proj₁ p)) (fn T) → All (λ p → Q (proj₁ p)) (shape T)
fn⇒shape [] [] = []
fn⇒shape (_ ∷ T) (e ∷ es) = e ∷ fn⇒shape T es

sumR-vanish : ∀ {w} T → All (λ t → proj₁ t w ≈ 0#) T → sumR T w Am.≈ᴹ Am.0ᴹ
sumR-vanish [] [] = Am.≈ᴹ-refl
sumR-vanish ((q , _ , P) ∷ T) (e ∷ es) =
  Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong e Am.≈ᴹ-refl) (Am.*ₗ-zeroˡ P)) (sumR-vanish T es))
              (Am.+ᴹ-identityˡ Am.0ᴹ)

-- Adding a row whose functional vanishes on the dual vectors of T keeps the identities sumR T w = P.
shift-col : ∀ {q w P} (T₀ T : List Row) → All (λ t → q (proj₁ (proj₂ t)) ≈ 0#) T →
            All (λ t → sumR T₀ (proj₁ (proj₂ t)) Am.≈ᴹ proj₂ (proj₂ t)) T →
            All (λ t → sumR ((q , w , P) ∷ T₀) (proj₁ (proj₂ t)) Am.≈ᴹ proj₂ (proj₂ t)) T
shift-col T₀ [] [] [] = []
shift-col {q} {w} {P} T₀ ((_ , z , _) ∷ T) (e ∷ es) (h ∷ hs) =
  Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong e Am.≈ᴹ-refl) (Am.*ₗ-zeroˡ P)) h) (Am.+ᴹ-identityˡ _) ∷
  shift-col {q} {w} {P} T₀ T es hs

-- Evaluating Σ q_t(·) P_t at the dual vector of any row returns its payload.
col-at : ∀ T → Bio (fn T) → All (λ t → sumR T (proj₁ (proj₂ t)) Am.≈ᴹ proj₂ (proj₂ t)) T
col-at [] nil = []
col-at ((q , w , P) ∷ T) (cons b qw cross) = head ∷ shift-col {q} {w} {P} T T (All.map proj₁ cross′) (col-at T b)
  where
    cross′ : All (λ t → q (proj₁ (proj₂ t)) ≈ 0# × proj₁ t w ≈ 0#) T
    cross′ = fn-All {Q = λ f v → q v ≈ 0# × f w ≈ 0#} T cross
    head : q w Am.*ₗ P Am.+ᴹ sumR T w Am.≈ᴹ P
    head = Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong qw Am.≈ᴹ-refl) (Am.*ₗ-identityˡ P))
                                    (sumR-vanish T (All.map proj₂ cross′)))
                       (Am.+ᴹ-identityʳ P)

-- Spans over A: bind and sums.
span-bind : ∀ {g h} {G : Am.Carrierᴹ → Set g} {H : Am.Carrierᴹ → Set h} →
            (∀ {x} → G x → FA.Span H x) → ∀ {x} → FA.Span G x → FA.Span H x
span-bind f (FA.gen g) = f g
span-bind f FA.span0 = FA.span0
span-bind f (FA.span+ a b) = FA.span+ (span-bind f a) (span-bind f b)
span-bind f (FA.span* a x) = FA.span* a (span-bind f x)
span-bind f (FA.span≈ e x) = FA.span≈ e (span-bind f x)

sumR-span : ∀ {h} {H : Am.Carrierᴹ → Set h} v T → All (λ t → FA.Span H (proj₂ (proj₂ t))) T → FA.Span H (sumR T v)
sumR-span v [] [] = FA.span0
sumR-span v ((q , _ , P) ∷ T) (h ∷ hs) = FA.span+ (FA.span* (q v) h) (sumR-span v T hs)

-- From x = p + e recover p = x − e.
sub-back : ∀ {x p e} → x Am.≈ᴹ p Am.+ᴹ e → p Am.≈ᴹ x Am.+ᴹ (- 1#) Am.*ₗ e
sub-back {x} {p} {e} h = Am.≈ᴹ-sym (let open AR in begin
  x Am.+ᴹ (- 1#) Am.*ₗ e ≈⟨ Am.+ᴹ-congʳ h ⟩
  (p Am.+ᴹ e) Am.+ᴹ (- 1#) Am.*ₗ e ≈⟨ Am.+ᴹ-assoc p e _ ⟩
  p Am.+ᴹ (e Am.+ᴹ (- 1#) Am.*ₗ e) ≈⟨ Am.+ᴹ-congˡ cancel ⟩
  p Am.+ᴹ Am.0ᴹ ≈⟨ Am.+ᴹ-identityʳ p ⟩
  p ∎)
  where
    import Relation.Binary.Reasoning.Setoid Am.≈ᴹ-setoid as AR
    cancel : e Am.+ᴹ (- 1#) Am.*ₗ e Am.≈ᴹ Am.0ᴹ
    cancel = let open AR in begin
      e Am.+ᴹ (- 1#) Am.*ₗ e ≈⟨ Am.+ᴹ-congʳ (Am.≈ᴹ-sym (Am.*ₗ-identityˡ e)) ⟩
      1# Am.*ₗ e Am.+ᴹ (- 1#) Am.*ₗ e ≈⟨ Am.≈ᴹ-sym (Am.*ₗ-distribʳ e 1# (- 1#)) ⟩
      (1# + - 1#) Am.*ₗ e ≈⟨ Am.*ₗ-cong (-‿inverseʳ 1#) Am.≈ᴹ-refl ⟩
      0# Am.*ₗ e ≈⟨ Am.*ₗ-zeroˡ e ⟩
      Am.0ᴹ ∎

-- Linear maps V → A.
record LinMap (M : Vec → Am.Carrierᴹ) : Set (c ⊔ ℓm ⊔ ℓa) where
  field
    m-cong : ∀ {x y} → x ≈ᴹ y → M x Am.≈ᴹ M y
    m-add : ∀ x y → M (x +ᴹ y) Am.≈ᴹ M x Am.+ᴹ M y
    m-smul : ∀ a x → M (a *ₗ x) Am.≈ᴹ a Am.*ₗ M x

  m-zero : M 0ᴹ Am.≈ᴹ Am.0ᴹ
  m-zero = Am.≈ᴹ-trans (m-cong (≈ᴹ-sym (*ₗ-zeroʳ 0#))) (Am.≈ᴹ-trans (m-smul 0# 0ᴹ) (Am.*ₗ-zeroˡ _))

-- The image of a span of generators is spanned by the images.
span-map : ∀ {M} → LinMap M → ∀ {g} {G : Vec → Set g} {x} → FV.Span G x → FA.Span (λ y → Σ Vec λ x′ → G x′ × y Am.≈ᴹ M x′) (M x)
span-map lm (FV.gen g) = FA.gen (_ , g , Am.≈ᴹ-refl)
span-map lm FV.span0 = FA.span≈ (Am.≈ᴹ-sym (LinMap.m-zero lm)) FA.span0
span-map lm (FV.span+ a b) = FA.span≈ (Am.≈ᴹ-sym (LinMap.m-add lm _ _)) (FA.span+ (span-map lm a) (span-map lm b))
span-map lm (FV.span* a x) = FA.span≈ (Am.≈ᴹ-sym (LinMap.m-smul lm a _)) (FA.span* a (span-map lm x))
span-map lm (FV.span≈ e x) = FA.span≈ (LinMap.m-cong lm e) (span-map lm x)

open import Data.Nat.Induction using (<-rec)

module _ (B : Blocks) where
  open Blocks B
  private module Bl = GI.Blk

  module _ (bf : ∀ i → GI.Blk B i (r i)) (M : Fin n → Vec → Am.Carrierᴹ) (LM : ∀ i → LinMap (M i)) where

    -- Flushed columns of block i: M i u for the columns u it used.
    Fl : Fin n → Am.Carrierᴹ → Set _
    Fl i y = Σ Vec λ x → Mem B (Bl.ls (bf i)) x × y Am.≈ᴹ M i x

    Flushed : Am.Carrierᴹ → Set _
    Flushed y = Σ (Fin n) λ i → Fl i y

    -- The span of the images of earlier blocks.
    Below : Fin n → Am.Carrierᴹ → Set _
    Below i y = Σ (Fin n) λ j → toℕ j < toℕ i × Σ Vec λ x → y Am.≈ᴹ M j x

    -- Relative factorization: Mᵢ v = Σₛ qᵢₛ(v) Pᵢₛ + e, with e in the span of the earlier images.
    Factorization : Set _
    Factorization = ∀ i v → Σ Am.Carrierᴹ λ e →
      FA.Span (Below i) e × (M i v Am.≈ᴹ sumC (canon B i (r i)) v Am.+ᴹ e)

    canon-sum : ∀ i v → sumC (canon B i (r i)) v ≡ sumR (Bl.T (bf i)) v
    canon-sum i v = ≡.sym (≡.trans (sumR-shape (Bl.T (bf i)) v) (≡.cong (λ L → sumC L v) (Bl.sh (bf i))))

    -- Block step: the images of block i lie in the span of the flushed columns, given the earlier blocks.
    block-span : Factorization → ∀ i → (∀ y → Below i y → FA.Span Flushed y) → ∀ v → FA.Span Flushed (M i v)
    block-span fac i IH v = FA.span≈ (Am.≈ᴹ-sym (proj₂ (proj₂ (fac i v)))) (FA.span+ sum-span (IH′ (proj₁ (fac i v)) (proj₁ (proj₂ (fac i v)))))
      where
        b = bf i
        IH′ : ∀ e → FA.Span (Below i) e → FA.Span Flushed e
        IH′ e = span-bind (λ {y} → IH y) {e}

        spanM : ∀ x → FV.Span (Mem B (Bl.ls b)) x → FA.Span Flushed (M i x)
        spanM x sx = span-bind (λ {y} f → FA.gen (i , f)) (span-map (LM i) sx)

        row-span : ∀ w P → sumR (Bl.T b) w Am.≈ᴹ P → FV.Span (Mem B (Bl.ls b)) w → FA.Span Flushed P
        row-span w P eq sw with fac i w
        ... | e , se , eqM = FA.span≈ (Am.≈ᴹ-sym (sub-back sub)) (FA.span+ (spanM w sw) (FA.span* (- 1#) (IH′ e se)))
          where
            sub : M i w Am.≈ᴹ P Am.+ᴹ e
            sub = Am.≈ᴹ-trans eqM (Am.+ᴹ-congʳ (Am.≈ᴹ-trans (Am.≈ᴹ-reflexive (canon-sum i w)) eq))

        rows-go : ∀ T′ → All (λ t → sumR (Bl.T b) (proj₁ (proj₂ t)) Am.≈ᴹ proj₂ (proj₂ t)) T′ →
                  All (λ t → FV.Span (Mem B (Bl.ls b)) (proj₁ (proj₂ t))) T′ →
                  All (λ t → FA.Span Flushed (proj₂ (proj₂ t))) T′
        rows-go [] [] [] = []
        rows-go ((_ , w , P) ∷ T′) (e ∷ es) (s ∷ ss) = row-span w P e s ∷ rows-go T′ es ss

        rows : All (λ t → FA.Span Flushed (proj₂ (proj₂ t))) (Bl.T b)
        rows = rows-go (Bl.T b) (col-at (Bl.T b) (Bl.bio b))
                 (fn-All {Q = λ f x → FV.Span (Mem B (Bl.ls b)) x} (Bl.T b) (Bl.spans b))

        sum-span : FA.Span Flushed (sumC (canon B i (r i)) v)
        sum-span = FA.span≈ (Am.≈ᴹ-reflexive (≡.sym (canon-sum i v))) (sumR-span v (Bl.T b) rows)

    -- Every image Mᵢ v lies in the span of the flushed columns { Mⱼ u : u among the first rⱼ columns }.
    flushed-spans : Factorization → ∀ i v → FA.Span Flushed (M i v)
    flushed-spans fac i v = <-rec (λ k → ∀ i → toℕ i ≡ k → ∀ v → FA.Span Flushed (M i v)) step (toℕ i) i ≡.refl v
      where
        step : ∀ k → (∀ {m} → m < k → ∀ i → toℕ i ≡ m → ∀ v → FA.Span Flushed (M i v)) →
               ∀ i → toℕ i ≡ k → ∀ v → FA.Span Flushed (M i v)
        step k ih i ≡.refl v = block-span fac i (λ { y (j , j<i , x , yM) → FA.span≈ (Am.≈ᴹ-sym yM) (ih j<i j ≡.refl x) }) v

  module _ (bf : ∀ i → GI.Blk B i (r i)) where

    -- Completeness. If the functionals of block i separate points, the columns it used span V.
    columns-complete : ∀ i → (∀ x y → All (λ p → proj₁ p x ≈ proj₁ p y) (canon B i (r i)) → x ≈ᴹ y) →
                       ∀ v → FV.Span (Mem B (Bl.ls (bf i))) v
    columns-complete i sep v = FS.columns-span (Mem B (Bl.ls (bf i))) (Bl.bio (bf i)) (Bl.lins (bf i)) (Bl.spans (bf i))
      (λ x y h → sep x y (≡.subst (All (λ p → proj₁ p x ≈ proj₁ p y)) (Bl.sh (bf i)) (fn⇒shape {Q = λ f → f x ≈ f y} (Bl.T (bf i)) h))) v
