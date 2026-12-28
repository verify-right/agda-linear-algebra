{-# OPTIONS --safe --without-K #-}
-- Minors of lower-triangular matrices and left inverses of truncated Gram kernels,
-- over an arbitrary commutative ring.
--
-- Index rows and columns of a d-th compound matrix by increasing words
-- (d-element subsets of Fin n), as in `Matrix.Compound`.
--
--   * `zero-block`: if M (d × d) vanishes on the rows 0, …, a and the columns
--     a, …, d − 1 together, then det M = 0. In each Leibniz term the a + 1 rows
--     0, …, a either use some column ≥ a, giving a zero factor, or share a
--     column below a by the pigeonhole principle, and then ε vanishes
--     (`Matrix.Determinant.Transpose.ε-repeat`).
--   * `minor-lower`: let A be lower triangular, w a monotone weight on letters
--     and total w the weight of a word. For increasing I, K with
--     total w I < total w K, the minor A_{I,K} vanishes. Some letter satisfies
--     Kₐ > Iₐ (`exceed`), so A(Iₓ, K_y) = 0 whenever x ≤ a ≤ y.
--   * `Downset.Gram.left-inverse`: let P and U be mutually inverse kernels on
--     increasing words that vanish when the column level exceeds the row level,
--     and s a diagonal of units with s² = 1. On the downset of level ≤ H the
--     signed Gram kernel s(I)·Σ_K P(I,K)P(J,K) has the explicit left inverse
--     Σ_{K ≤ H} U(K,I)U(K,J)·s(J). Triangularity makes every sum over all
--     words equal to its truncation to the downset, so the full inverse
--     relations of P and U restrict to the downset.
--
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea, 1959,
--   Chapter I, §4 (compound matrices; the compound of a triangular matrix is
--   triangular in the lexicographic order). `minor-lower` uses the coarser
--   weight order, which is the one needed for energy truncation.
-- Related: openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
--   lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalTriangular.lean,
--   `eq_or_weight_lt_of_pascalMinor_ne_zero` (the Pascal case, proved there by
--   a permutation-sum argument).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.CompoundTriangular {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; inject≤; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; map)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₁)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix)
import Matrix.Base semiring as MB
open import Matrix.Determinant R using (Row; box; box-cong; box-scale; box-swap; box-const-zero; term; det)
open import Matrix.Determinant.Sign R using (ε; Increasing; increasing?; increasing-strict)
open import Matrix.Determinant.Transpose R using (ε-repeat)
open import Matrix.CauchyBinet R using (increasing-weight; pick)
open import Matrix.Compound R using (Word; Kernel; minor; minor-det; Σinc; δ; δ-sym)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

private
  variable n d : ℕ

------------------------------------------------------------------------
-- A zero block of total size d + 1 forces det = 0

private
  term-zero : ∀ {m d} (rs : Vec (Row m) d) (σ : Vec (Fin m) d) x →
    lookup rs x (lookup σ x) ≈ 0# → term rs σ ≈ 0#
  term-zero (r ∷ rs) (a ∷ σ) Fin.zero z = trans (*-congʳ z) (zeroˡ _)
  term-zero (r ∷ rs) (a ∷ σ) (Fin.suc x) z = trans (*-congˡ (term-zero rs σ x z)) (zeroʳ _)

  -- The a + 1 positions 0, …, a cannot take distinct letters below a.
  crowded : ∀ {d} (σ : Vec (Fin d) d) (a : Fin d) →
    (∀ x → toℕ x ℕ.≤ toℕ a → toℕ (lookup σ x) ℕ.< toℕ a) → ε σ ≈ 0#
  crowded {d} σ a below = collide (FP.pigeonhole (NP.n<1+n (toℕ a)) f)
    where
    a<d : suc (toℕ a) ℕ.≤ d
    a<d = FP.toℕ<n a
    pos : Fin (suc (toℕ a)) → Fin d
    pos x = inject≤ x a<d
    f : Fin (suc (toℕ a)) → Fin (toℕ a)
    f x = fromℕ< (below (pos x) (P.subst (ℕ._≤ toℕ a) (P.sym (FP.toℕ-inject≤ x a<d)) (NP.≤-pred (FP.toℕ<n x))))
    collide : ∃₂ (λ i j → i Fin.< j × f i P.≡ f j) → ε σ ≈ 0#
    collide (i , j , i<j , eq) = ε-repeat σ lt same
      where
      lt : pos i Fin.< pos j
      lt = P.subst₂ ℕ._<_ (P.sym (FP.toℕ-inject≤ i a<d)) (P.sym (FP.toℕ-inject≤ j a<d)) i<j
      same : lookup σ (pos i) P.≡ lookup σ (pos j)
      same = FP.toℕ-injective (P.trans (P.sym (FP.toℕ-fromℕ< _)) (P.trans (P.cong toℕ eq) (FP.toℕ-fromℕ< _)))

zero-block : ∀ {d} (M : Matrix d d) (a : Fin d) →
  (∀ x y → toℕ x ℕ.≤ toℕ a → toℕ a ℕ.≤ toℕ y → M x y ≈ 0#) → det M ≈ 0#
zero-block {d} M a z = trans (box-cong {m = d} {d = d} summand) (box-const-zero {m = d} {d = d})
  where
  summand : ∀ σ → ε σ * term (tabulate M) σ ≈ 0#
  summand σ with FP.any? (λ x → (toℕ x NP.≤? toℕ a) ×? (toℕ a NP.≤? toℕ (lookup σ x)))
  ... | yes (x , x≤a , a≤σx) = trans (*-congˡ (term-zero (tabulate M) σ x
          (trans (reflexive (P.cong (λ r → r (lookup σ x)) (lookup∘tabulate M x))) (z x (lookup σ x) x≤a a≤σx))))
        (zeroʳ _)
  ... | no none = trans (*-congʳ (crowded σ a (λ x x≤a → NP.≰⇒> (λ a≤ → none (x , x≤a , a≤))))) (zeroˡ _)

------------------------------------------------------------------------
-- Minors of lower-triangular matrices

-- Total weight of a word.
total : (Fin n → ℕ) → Vec (Fin n) d → ℕ
total w [] = 0
total w (a ∷ v) = w a ℕ.+ total w v

-- A word of larger total weight is larger at some position.
exceed : (w : Fin n → ℕ) (I K : Vec (Fin n) d) → total w I ℕ.< total w K →
  ∃ λ x → w (lookup I x) ℕ.< w (lookup K x)
exceed w [] [] ()
exceed w (i ∷ I) (k ∷ K) lt with w i NP.<? w k
... | yes p = Fin.zero , p
... | no ¬p with exceed w I K (NP.+-cancelˡ-< (w k) (total w I) (total w K)
                   (NP.≤-<-trans (NP.+-monoˡ-≤ (total w I) (NP.≮⇒≥ ¬p)) lt))
...   | x , q = Fin.suc x , q

increasing-mono : ∀ {ℓ′} (S : Word n d) → Increasing ℓ′ S → ∀ {x y} →
  toℕ x ℕ.≤ toℕ y → toℕ (lookup S x) ℕ.≤ toℕ (lookup S y)
increasing-mono S inc x≤y with NP.m≤n⇒m<n∨m≡n x≤y
... | inj₁ x<y = NP.<⇒≤ (increasing-strict S inc x<y)
... | inj₂ x≡y = NP.≤-reflexive (P.cong (λ t → toℕ (lookup S t)) (FP.toℕ-injective x≡y))

Lower : Matrix n n → Set ℓ
Lower A = ∀ i j → toℕ i ℕ.< toℕ j → A i j ≈ 0#

Monotone : (Fin n → ℕ) → Set
Monotone w = ∀ i j → toℕ i ℕ.≤ toℕ j → w i ℕ.≤ w j

minor-lower : (A : Matrix n n) → Lower A → (w : Fin n → ℕ) → Monotone w →
  (I K : Word n d) → Increasing 0 I → Increasing 0 K → total w I ℕ.< total w K → minor A I K ≈ 0#
minor-lower A low w mono I K incI incK lt with exceed w I K lt
... | a , wa = trans (minor-det A I K) (zero-block _ a zeros)
  where
  gap : toℕ (lookup I a) ℕ.< toℕ (lookup K a)
  gap = NP.≰⇒> (λ K≤I → NP.<⇒≱ wa (mono _ _ K≤I))
  zeros : ∀ x y → toℕ x ℕ.≤ toℕ a → toℕ a ℕ.≤ toℕ y → A (lookup I x) (lookup K y) ≈ 0#
  zeros x y x≤a a≤y = low _ _ (NP.≤-<-trans (increasing-mono I incI x≤a) (NP.<-≤-trans gap (increasing-mono K incK a≤y)))

------------------------------------------------------------------------
-- Sums over a downset of increasing words

private
  weight-yes : (S : Word n d) → Increasing 0 S → increasing-weight S ≈ 1#
  weight-yes S inc with increasing? 0 S
  ... | yes _ = refl
  ... | no ¬inc = ⊥-elim (¬inc inc)

  weight-no : (S : Word n d) → ¬ Increasing 0 S → increasing-weight S ≈ 0#
  weight-no S ¬inc with increasing? 0 S
  ... | yes inc = ⊥-elim (¬inc inc)
  ... | no _ = refl

module Downset {n d : ℕ} (lev : Word n d → ℕ) (H : ℕ) where

  Label : Word n d → Set
  Label K = Increasing 0 K × lev K ℕ.≤ H

  -- The 0/1 weight of a decision.
  select : ∀ {A : Set} → Dec A → Carrier
  select (yes _) = 1#
  select (no _) = 0#

  Label? : (K : Word n d) → Dec (Label K)
  Label? K = increasing? 0 K ×? (lev K NP.≤? H)

  χ : Word n d → Carrier
  χ K = select (lev K NP.≤? H)

  -- Σ over the increasing words of level ≤ H.
  Σ≤ : (Word n d → Carrier) → Carrier
  Σ≤ F = Σinc (λ K → χ K * F K)

  private
    χ-yes : ∀ K → lev K ℕ.≤ H → χ K ≈ 1#
    χ-yes K h with lev K NP.≤? H
    ... | yes _ = refl
    ... | no ¬h = ⊥-elim (¬h h)

    χ-no : ∀ K → ¬ lev K ℕ.≤ H → χ K ≈ 0#
    χ-no K ¬h with lev K NP.≤? H
    ... | yes h = ⊥-elim (¬h h)
    ... | no _ = refl

    ω : Word n d → Carrier
    ω K = increasing-weight K * χ K

    ω-label : ∀ K → Label K → ω K ≈ 1#
    ω-label K (inc , h) = trans (*-cong (weight-yes K inc) (χ-yes K h)) (*-identityˡ 1#)

    -- Σ≤ F as a single weighted box.
    unfold : ∀ F → Σ≤ F ≈ box {m = n} {d = d} (λ K → ω K * F K)
    unfold F = box-cong {m = n} {d = d} (λ K → sym (*-assoc _ _ _))

  -- Σ≤ F is the sum over all words, weighted 1 on labels and 0 elsewhere.
  Σ≤-select : ∀ F → Σ≤ F ≈ box {m = n} {d = d} (λ K → select (Label? K) * F K)
  Σ≤-select F = trans (unfold F) (box-cong {m = n} {d = d} (λ K → *-congʳ (weight K)))
    where
    weight : ∀ K → ω K ≈ select (Label? K)
    weight K = by (increasing? 0 K) (lev K NP.≤? H)
      where
      by : (i : Dec (Increasing 0 K)) (h : Dec (lev K ℕ.≤ H)) → ω K ≈ select (i ×? h)
      by (yes inc) (yes h) = ω-label K (inc , h)
      by (yes inc) (no ¬h) = trans (*-congˡ (χ-no K ¬h)) (zeroʳ _)
      by (no ¬inc) h = trans (*-congʳ (weight-no K ¬inc)) (zeroˡ _)

  Σ≤-cong : ∀ {F G : Word n d → Carrier} → (∀ K → Label K → F K ≈ G K) → Σ≤ F ≈ Σ≤ G
  Σ≤-cong {F} {G} e = trans (unfold F) (trans (box-cong {m = n} {d = d} step) (sym (unfold G)))
    where
    vanish : ∀ {x y} K → increasing-weight K * χ K ≈ 0# → (increasing-weight K * χ K) * x ≈ (increasing-weight K * χ K) * y
    vanish K z = trans (*-congʳ z) (trans (zeroˡ _) (sym (trans (*-congʳ z) (zeroˡ _))))
    step : ∀ K → ω K * F K ≈ ω K * G K
    step K = by (increasing? 0 K) (lev K NP.≤? H)
      where
      by : Dec (Increasing 0 K) → Dec (lev K ℕ.≤ H) → ω K * F K ≈ ω K * G K
      by (yes inc) (yes h) = *-congˡ (e K (inc , h))
      by (yes inc) (no ¬h) = vanish K (trans (*-congˡ (χ-no K ¬h)) (zeroʳ _))
      by (no ¬inc) _ = vanish K (trans (*-congʳ (weight-no K ¬inc)) (zeroˡ _))

  -- A summand vanishing above level H can be summed over all increasing words.
  Σ≤-full : ∀ (F : Word n d → Carrier) → (∀ K → Increasing 0 K → ¬ lev K ℕ.≤ H → F K ≈ 0#) → Σ≤ F ≈ Σinc F
  Σ≤-full F vanish = box-cong {m = n} {d = d} step
    where
    step : ∀ K → increasing-weight K * (χ K * F K) ≈ increasing-weight K * F K
    step K = by (increasing? 0 K) (lev K NP.≤? H)
      where
      by : Dec (Increasing 0 K) → Dec (lev K ℕ.≤ H) →
        increasing-weight K * (χ K * F K) ≈ increasing-weight K * F K
      by (yes inc) (yes h) = *-congˡ (trans (*-congʳ (χ-yes K h)) (*-identityˡ _))
      by (yes inc) (no ¬h) = *-congˡ (trans (*-congˡ (vanish K inc ¬h)) (trans (zeroʳ _) (sym (vanish K inc ¬h))))
      by (no ¬inc) _ = trans (*-congʳ (weight-no K ¬inc)) (trans (zeroˡ _) (sym (trans (*-congʳ (weight-no K ¬inc)) (zeroˡ _))))

  Σ≤-scale : ∀ x (F : Word n d → Carrier) → x * Σ≤ F ≈ Σ≤ (λ K → x * F K)
  Σ≤-scale x F = begin
    x * Σ≤ F                                     ≈⟨ *-congˡ (unfold F) ⟩
    x * box {m = n} {d = d} (λ K → ω K * F K)    ≈⟨ box-scale {m = n} {d = d} x _ ⟨
    box {m = n} {d = d} (λ K → x * (ω K * F K))  ≈⟨ box-cong {m = n} {d = d} (λ K → solve 3 (λ x w f → x :* (w :* f) := w :* (x :* f)) refl x (ω K) (F K)) ⟩
    box {m = n} {d = d} (λ K → ω K * (x * F K))  ≈⟨ unfold (λ K → x * F K) ⟨
    Σ≤ (λ K → x * F K)                           ∎

  Σ≤-scaleʳ : ∀ x (F : Word n d → Carrier) → Σ≤ F * x ≈ Σ≤ (λ K → F K * x)
  Σ≤-scaleʳ x F = trans (*-comm _ x) (trans (Σ≤-scale x F) (Σ≤-cong (λ K _ → *-comm x (F K))))

  Σ≤-swap : ∀ (F : Word n d → Word n d → Carrier) → Σ≤ (λ M → Σ≤ (λ K → F M K)) ≈ Σ≤ (λ K → Σ≤ (λ M → F M K))
  Σ≤-swap F = begin
    Σ≤ (λ M → Σ≤ (λ K → F M K))
      ≈⟨ trans (unfold _) (box-cong {m = n} {d = d} (λ M → *-congˡ (unfold (F M)))) ⟩
    box {m = n} {d = d} (λ M → ω M * box {m = n} {d = d} (λ K → ω K * F M K))
      ≈⟨ box-cong {m = n} {d = d} (λ M → sym (box-scale {m = n} {d = d} (ω M) _)) ⟩
    box {m = n} {d = d} (λ M → box {m = n} {d = d} (λ K → ω M * (ω K * F M K)))
      ≈⟨ box-swap {m = n} {k = n} {d = d} {e = d} _ ⟩
    box {m = n} {d = d} (λ K → box {m = n} {d = d} (λ M → ω M * (ω K * F M K)))
      ≈⟨ box-cong {m = n} {d = d} (λ K → box-cong {m = n} {d = d} (λ M →
           solve 3 (λ a b f → a :* (b :* f) := b :* (a :* f)) refl (ω M) (ω K) (F M K))) ⟩
    box {m = n} {d = d} (λ K → box {m = n} {d = d} (λ M → ω K * (ω M * F M K)))
      ≈⟨ box-cong {m = n} {d = d} (λ K → box-scale {m = n} {d = d} (ω K) _) ⟩
    box {m = n} {d = d} (λ K → ω K * box {m = n} {d = d} (λ M → ω M * F M K))
      ≈⟨ trans (box-cong {m = n} {d = d} (λ K → *-congˡ (sym (unfold (λ M → F M K))))) (sym (unfold _)) ⟩
    Σ≤ (λ K → Σ≤ (λ M → F M K)) ∎

  -- The Kronecker kernel picks out a label.
  Σ≤-δ : ∀ T (F : Word n d → Carrier) → Label T → Σ≤ (λ K → δ T K * F K) ≈ F T
  Σ≤-δ T F lab = begin
    Σ≤ (λ K → δ T K * F K)                               ≈⟨ unfold _ ⟩
    box {m = n} {d = d} (λ K → ω K * (δ T K * F K))      ≈⟨ box-cong {m = n} {d = d} (λ K → solve 3 (λ w x f → w :* (x :* f) := x :* (w :* f)) refl (ω K) (δ T K) (F K)) ⟩
    box {m = n} {d = d} (λ K → δ T K * (ω K * F K))      ≈⟨ pick T (λ K → ω K * F K) ⟩
    ω T * F T                                            ≈⟨ trans (*-congʳ (ω-label T lab)) (*-identityˡ _) ⟩
    F T                                                  ∎

  ----------------------------------------------------------------------
  -- Left inverse of a signed Gram kernel

  module Gram (P U : Kernel n n d) (s : Word n d → Carrier)
    (PU : ∀ I J → Increasing 0 I → Increasing 0 J → Σinc (λ K → P I K * U K J) ≈ δ I J)
    (UP : ∀ I J → Increasing 0 I → Increasing 0 J → Σinc (λ K → U I K * P K J) ≈ δ I J)
    (P-lower : ∀ I K → Increasing 0 I → Increasing 0 K → lev I ℕ.< lev K → P I K ≈ 0#)
    (U-lower : ∀ I K → Increasing 0 I → Increasing 0 K → lev I ℕ.< lev K → U I K ≈ 0#)
    (s² : ∀ K → s K * s K ≈ 1#) where

    gram : Kernel n n d
    gram I J = s I * Σinc (λ K → P I K * P J K)

    inverse : Kernel n n d
    inverse I J = Σ≤ (λ K → U K I * U K J) * s J

    private
      -- Rows of a label see only labels.
      truncate : ∀ (A : Kernel n n d) → (∀ I K → Increasing 0 I → Increasing 0 K → lev I ℕ.< lev K → A I K ≈ 0#) →
        ∀ I (F : Word n d → Carrier) → Label I → Σ≤ (λ K → A I K * F K) ≈ Σinc (λ K → A I K * F K)
      truncate A low I F (incI , hI) = Σ≤-full _ (λ K incK ¬h →
        trans (*-congʳ (low I K incI incK (NP.≤-<-trans hI (NP.≰⇒> ¬h)))) (zeroˡ _))

      UP≤ : ∀ K T → Label K → Label T → Σ≤ (λ M → U K M * P M T) ≈ δ K T
      UP≤ K T labK (incT , _) = trans (truncate U U-lower K (λ M → P M T) labK) (UP K T (proj₁ labK) incT)

      rearrange : ∀ a b x y → (a * b) * (x * y) ≈ (a * y) * (b * x)
      rearrange = solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* y) :* (b :* x)) refl


    left-inverse : ∀ I J → Label I → Label J → Σ≤ (λ M → inverse I M * gram M J) ≈ δ I J
    left-inverse I J labI labJ = begin
      Σ≤ (λ M → inverse I M * gram M J)
        ≈⟨ Σ≤-cong (λ M _ → signs M) ⟩
      Σ≤ (λ M → X M * Σinc (λ T → P M T * P J T))
        ≈⟨ Σ≤-cong (λ M labM → *-congˡ (sym (truncate P P-lower M (λ T → P J T) labM))) ⟩
      Σ≤ (λ M → X M * Σ≤ (λ T → P M T * P J T))
        ≈⟨ Σ≤-cong (λ M _ → expand M) ⟩
      Σ≤ (λ M → Σ≤ (λ K → Σ≤ (λ T → (U K I * U K M) * (P M T * P J T))))
        ≈⟨ Σ≤-swap _ ⟩
      Σ≤ (λ K → Σ≤ (λ M → Σ≤ (λ T → (U K I * U K M) * (P M T * P J T))))
        ≈⟨ Σ≤-cong (λ K _ → Σ≤-swap _) ⟩
      Σ≤ (λ K → Σ≤ (λ T → Σ≤ (λ M → (U K I * U K M) * (P M T * P J T))))
        ≈⟨ Σ≤-cong (λ K _ → Σ≤-cong (λ T _ → collect K T)) ⟩
      Σ≤ (λ K → Σ≤ (λ T → (U K I * P J T) * Σ≤ (λ M → U K M * P M T)))
        ≈⟨ Σ≤-cong (λ K labK → Σ≤-cong (λ T labT → trans (*-congˡ (UP≤ K T labK labT)) (*-comm _ _))) ⟩
      Σ≤ (λ K → Σ≤ (λ T → δ K T * (U K I * P J T)))
        ≈⟨ Σ≤-cong (λ K labK → Σ≤-δ K (λ T → U K I * P J T) labK) ⟩
      Σ≤ (λ K → U K I * P J K)
        ≈⟨ Σ≤-cong (λ K _ → *-comm _ _) ⟩
      Σ≤ (λ K → P J K * U K I)
        ≈⟨ truncate P P-lower J (λ K → U K I) labJ ⟩
      Σinc (λ K → P J K * U K I)
        ≈⟨ PU J I (proj₁ labJ) (proj₁ labI) ⟩
      δ J I
        ≈⟨ δ-sym J I ⟩
      δ I J ∎
      where
      X : Word n d → Carrier
      X M = Σ≤ (λ K → U K I * U K M)
      signs : ∀ M → inverse I M * gram M J ≈ X M * Σinc (λ T → P M T * P J T)
      signs M = trans (solve 3 (λ x t g → (x :* t) :* (t :* g) := x :* ((t :* t) :* g)) refl (X M) (s M) _)
        (*-congˡ (trans (*-congʳ (s² M)) (*-identityˡ _)))
      expand : ∀ M → X M * Σ≤ (λ T → P M T * P J T) ≈ Σ≤ (λ K → Σ≤ (λ T → (U K I * U K M) * (P M T * P J T)))
      expand M = trans (Σ≤-scaleʳ _ (λ K → U K I * U K M))
        (Σ≤-cong (λ K _ → Σ≤-scale (U K I * U K M) (λ T → P M T * P J T)))
      collect : ∀ K T → Σ≤ (λ M → (U K I * U K M) * (P M T * P J T)) ≈ (U K I * P J T) * Σ≤ (λ M → U K M * P M T)
      collect K T = trans (Σ≤-cong (λ M _ → rearrange (U K I) (U K M) (P M T) (P J T)))
        (sym (Σ≤-scale (U K I * P J T) (λ M → U K M * P M T)))
