{-# OPTIONS --safe --without-K #-}
-- Iterated greedy column flush with activity-indexed state.
--
-- Data. Blocks i : Fin n carry rᵢ rows (qᵢₛ , zᵢₛ , Pᵢₛ), s < rᵢ: linear functionals qᵢₛ on V, dual vectors zᵢₛ with
-- qᵢₛ(zᵢₛ′) = δ (the constructive form of "the rows are independent", cf. Arithmetic.RelativeFactorization) and a
-- payload Pᵢₛ (the column of the relative rank factorization). The rows are not required to be a basis of the dual space.
--
-- Run. The greedy choice picks columns u₀, u₁, … one per time step t. Block i is *active* at step t when t < rᵢ and
-- then receives its row t. The state of block i with m rows is a list T of rows (qᵢₛ, wₛ, Pᵢₛ), s < m, whose
-- pairs (qᵢₛ, wₛ) form a biorthogonal system (Arithmetic.BiorthogonalExtension) with dual vectors wₛ in the span of
-- the columns `ls` used so far by this block. At step t the constrained blocks are the active ones; `GreedyStepList.stageL`
-- picks u with ℓᵢ(u) = qᵢₜ(res Fᵢ u) ≠ 0 for each active i, and `extend` adds the row.
--
-- Hypothesis on the field. Step t needs length(active t) + 1 distinct scalars, `scalars`. If an extra block
-- (for example the identity block q′ₛ = the coordinate functionals, used for invertibility of U) is constrained at every
-- step, it counts in length(active t). The scalar count is an explicit parameter.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ; _⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyIterate {c ℓ ℓm} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) (X : Set) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _⊓_)
import Data.Nat.Base as ℕ
open import Data.Nat.Properties using (≮⇒≥; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; m⊓n≤m; <⇒≤; <-trans; <⇒≢; ≤-trans; n≤1+n; _<?_; +-cancelʳ-≡)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; filter; allFin)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻; ∈-allFin)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Arithmetic.BiorthogonalExtension R V inv
open import Arithmetic.FlushState R V inv using (Span; gen; Span-mono)
open import Arithmetic.FlushSpan R V inv using (AllIn; extend-span)
import Arithmetic.GreedyStep R V _≟_ inv 1≢0 S ι as GSt
import Arithmetic.GreedyStepList R V _≟_ inv 1≢0 S ι as GS
import Arithmetic.ColumnFlush R _≟_ inv as CF
open import Arithmetic.BiorthogonalResidual R V inv using (res-ext-self; res-ext-keeps; res-cong; fresh-schur)

-- Rows (q, dual vector, payload) and their projections.
Row : Set _
Row = Fun × Vec × X

fn : List Row → List Pair
fn = map (λ t → proj₁ t , proj₁ (proj₂ t))

shape : List Row → List (Fun × X)
shape = map (λ t → proj₁ t , proj₂ (proj₂ t))

-- Update wₛ ↦ wₛ − q(wₛ)·w of the dual vectors, as in `upd`.
updR : Fun → Vec → List Row → List Row
updR q w [] = []
updR q w ((q′ , w′ , x) ∷ T) = (q′ , w′ +ᴹ (- q w′) *ₗ w , x) ∷ updR q w T

fn-upd : ∀ q w T → fn (updR q w T) ≡ upd q w (fn T)
fn-upd q w [] = ≡.refl
fn-upd q w (_ ∷ T) = ≡.cong (_ ∷_) (fn-upd q w T)

shape-upd : ∀ q w T → shape (updR q w T) ≡ shape T
shape-upd q w [] = ≡.refl
shape-upd q w (_ ∷ T) = ≡.cong (_ ∷_) (shape-upd q w T)

shape-All : ∀ {a} {Q : Fun → Set a} T → All (λ p → Q (proj₁ p)) (shape T) → All (λ p → Q (proj₁ p)) (fn T)
shape-All [] [] = []
shape-All (_ ∷ T) (e ∷ es) = e ∷ shape-All T es

-- Data of the blocks.
record Blocks : Set (c ⊔ ℓ ⊔ ℓm) where
  field
    n : ℕ
    r : Fin n → ℕ
    q : Fin n → ℕ → Fun
    z : Fin n → ℕ → Vec
    P : Fin n → ℕ → X
    lin : ∀ i s → s < r i → Lin (q i s)
    dual : ∀ i s → s < r i → q i s (z i s) ≈ 1#
    off : ∀ i s s′ → s < r i → s′ < r i → ¬ (s ≡ s′) → q i s (z i s′) ≈ 0#

module _ (B : Blocks) where
  open Blocks B

  -- Membership up to ≈ᴹ: the generating set of the columns used so far.
  Mem : List Vec → Vec → Set ℓm
  Mem ls x = Any (λ y → x ≈ᴹ y) ls

  Mem-there : ∀ {u ls x} → Mem ls x → Mem (u ∷ ls) x
  Mem-there = there

  -- Sequential freshness: each column lies outside the span of the earlier ones (listed after it).
  data Fresh : List Vec → Set (c ⊔ ℓm) where
    [] : Fresh []
    _∷_ : ∀ {x xs} → ¬ Span (Mem xs) x → Fresh xs → Fresh (x ∷ xs)

  canon : Fin n → ℕ → List (Fun × X)
  canon i zero = []
  canon i (suc s) = (q i s , P i s) ∷ canon i s

  -- State of block i after m rows.
  record Blk (i : Fin n) (m : ℕ) : Set (c ⊔ ℓ ⊔ ℓm) where
    field
      T : List Row
      ls : List Vec
      bio : Bio (fn T)
      lins : LinAll (fn T)
      sh : shape T ≡ canon i m
      spans : AllIn (Mem ls) (fn T)
      len : length ls ≡ m
      -- the residual of the state vanishes on the columns used (they lie in the span of the dual vectors)
      res0 : ∀ {x} → Mem ls x → res (fn T) x ≈ᴹ 0ᴹ
      -- the columns used are independent
      fresh : Fresh ls

  canon-vanish : ∀ i t m → m ≤ t → t < r i → All (λ p → proj₁ p (z i t) ≈ 0#) (canon i m)
  canon-vanish i t zero _ _ = []
  canon-vanish i t (suc m) m<t t<r =
    off i m t (<-trans m<t t<r) t<r (<⇒≢ m<t) ∷ canon-vanish i t m (≤-trans (n≤1+n m) m<t) t<r

  -- The functionals of a block that has used m ≤ t rows vanish at the dual vector z i t.
  blk-vanish : ∀ {i m} t → m ≤ t → t < r i → (b : Blk i m) → All (λ p → proj₁ p (z i t) ≈ 0#) (fn (Blk.T b))
  blk-vanish {i} {m} t m≤t t<r b =
    shape-All (Blk.T b) (≡.subst (All (λ p → proj₁ p (z i t) ≈ 0#)) (≡.sym (Blk.sh b)) (canon-vanish i t m m≤t t<r))

  -- Add row m with the column u.
  ext : ∀ {i m} → m < r i → (b : Blk i m) → ∀ u d → q i m (res (fn (Blk.T b)) u) * d ≈ 1# → Blk i (suc m)
  ext {i} {m} m<r b u d cd = record
    { T = (q i m , w , P i m) ∷ updR (q i m) w T
    ; ls = u ∷ ls
    ; bio = ≡.subst Bio (≡.sym eqf) (extend (lin i m m<r) bio lins u d cd)
    ; lins = ≡.subst LinAll (≡.sym eqf) (lin i m m<r ∷ GSt.linall-upd {q i m} {w} lins)
    ; sh = ≡.trans (≡.cong ((q i m , P i m) ∷_) (shape-upd (q i m) w T)) (≡.cong ((q i m , P i m) ∷_) sh)
    ; spans = ≡.subst (AllIn (Mem (u ∷ ls))) (≡.sym eqf)
        (extend-span (Mem (u ∷ ls)) d (gen (here ≈ᴹ-refl)) (All.map (Span-mono there) spans))
    ; len = ≡.cong suc len
    ; res0 = λ {x} mx → ≡.subst (λ L → res L x ≈ᴹ 0ᴹ) (≡.sym eqf) (res0′ mx)
    ; fresh = fresh-schur 1≢0 (lin i m m<r) lins (λ {x} mx → res0 mx) u d cd ∷ Blk.fresh b
    }
    where
      open Blk b
      w = d *ₗ res (fn T) u
      eqf : fn ((q i m , w , P i m) ∷ updR (q i m) w T) ≡ (q i m , w) ∷ upd (q i m) w (fn T)
      eqf = ≡.cong ((q i m , w) ∷_) (fn-upd (q i m) w T)
      lin′ : LinAll ((q i m , w) ∷ upd (q i m) w (fn T))
      lin′ = lin i m m<r ∷ GSt.linall-upd lins
      res0′ : ∀ {x} → Mem (u ∷ ls) x → res ((q i m , w) ∷ upd (q i m) w (fn T)) x ≈ᴹ 0ᴹ
      res0′ (here e) = ≈ᴹ-trans (res-cong _ lin′ e) (res-ext-self (lin i m m<r) lins u d cd)
      res0′ (there mx) = res-ext-keeps (lin i m m<r) lins w _ (res0 mx)

  -- Columns used by block i after t steps: min t rᵢ.
  cnt : Fin n → ℕ → ℕ
  cnt i t = t ⊓ r i

  cnt-active : ∀ {i t} → t < r i → cnt i t ≡ t
  cnt-active t<r = m≤n⇒m⊓n≡m (<⇒≤ t<r)

  cnt-active′ : ∀ {i t} → t < r i → cnt i (suc t) ≡ suc t
  cnt-active′ t<r = m≤n⇒m⊓n≡m t<r

  cnt-frozen : ∀ {i t} → ¬ (t < r i) → cnt i (suc t) ≡ cnt i t
  cnt-frozen {i} {t} nl = ≡.trans (m≥n⇒m⊓n≡n (≤-trans r≤t (n≤1+n t))) (≡.sym (m≥n⇒m⊓n≡n r≤t))
    where
      r≤t : r i ≤ t
      r≤t = ≮⇒≥ nl

  cast : ∀ {i m m′} → m ≡ m′ → Blk i m → Blk i m′
  cast = ≡.subst (Blk _)

  ls-cast : ∀ {i m m′} (e : m ≡ m′) (b : Blk i m) → Blk.ls (cast e b) ≡ Blk.ls b
  ls-cast ≡.refl b = ≡.refl

  -- State after t steps: the columns chosen so far (newest first) and, for every block, its state. The columns
  -- of block i form a suffix of `us`, i.e. its first rᵢ columns.
  record Run (t : ℕ) : Set (c ⊔ ℓ ⊔ ℓm) where
    field
      us : List Vec
      us-len : length us ≡ t
      blk : ∀ i → Blk i (cnt i t)
      pre : ∀ i → Σ (List Vec) λ p → us ≡ p ++ Blk.ls (blk i)

  run0 : Run 0
  run0 = record
    { us = [] ; us-len = ≡.refl
    ; blk = λ i → record { T = [] ; ls = [] ; bio = nil ; lins = [] ; sh = ≡.refl ; spans = [] ; len = ≡.refl ; res0 = λ () ; fresh = [] }
    ; pre = λ i → [] , ≡.refl }

  actives : ℕ → List (Fin n)
  actives t = filter (λ i → t <? r i) (allFin n)

  -- A list of length zero is empty.
  length-zero : ∀ {A : Set} (p : List A) → length p ≡ 0 → p ≡ []
  length-zero [] e = ≡.refl

  -- If the block used all t columns so far, no column precedes its own list.
  pre-empty : ∀ {t} {us ls p : List Vec} → length us ≡ t → length ls ≡ t → us ≡ p ++ ls → p ≡ []
  pre-empty {t} {us} {ls} {p} lu ll e =
    length-zero p (+-cancelʳ-≡ t (length p) 0 (≡.trans (≡.cong (length p ℕ.+_) (≡.sym ll)) (≡.trans eq1 lu)))
    where eq1 : length p ℕ.+ length ls ≡ length us
          eq1 = ≡.trans (≡.sym (length-++ p)) (≡.cong length (≡.sym e))

  module _ (scal : ∀ t → Σ (Fin (suc (length (actives t))) → S) (CF.Distinct ι GS.ray)) where

    -- One greedy step: the constrained blocks are those with t < rᵢ.
    step : ∀ t → Run t → Run (suc t)
    step t ρ = record { us = u ∷ us ; us-len = ≡.cong suc us-len ; blk = blk′ ; pre = pre′ }
      where
        open Run ρ
        act : ∀ {i} → i ∈ actives t → t < r i
        act {i} i∈ = proj₂ (∈-filter⁻ {A = Fin n} {p = 0ℓ} {P = λ j → t < r j} (λ j → t <? r j) {xs = allFin n} i∈)
        mem : ∀ {i} → t < r i → i ∈ actives t
        mem t<r = ∈-filter⁺ {P = λ j → t < r j} (λ j → t <? r j) (∈-allFin _) t<r
        st = GS.stageL (actives t) (λ i → q i t) (λ i → z i t) (λ i → fn (Blk.T (blk i)))
               (λ i i∈ → lin i t (act i∈)) (λ i i∈ → Blk.lins (blk i)) (λ i i∈ → dual i t (act i∈))
               (λ i i∈ → blk-vanish t (m⊓n≤m t (r i)) (act i∈) (blk i)) (proj₁ (scal t)) (proj₂ (scal t))
        u = proj₁ st
        good = proj₂ st

        -- the extended state of an active block
        grow : ∀ i → t < r i → Blk i (suc (cnt i t))
        grow i t<r = ext (≡.subst (_< r i) (≡.sym (cnt-active t<r)) t<r) (blk i) u (proj₁ s) (proj₂ s)
          where
            nz : ¬ (q i (cnt i t) (res (fn (Blk.T (blk i))) u) ≈ 0#)
            nz = ≡.subst (λ m → ¬ (q i m (res (fn (Blk.T (blk i))) u) ≈ 0#)) (≡.sym (cnt-active t<r)) (good i (mem t<r))
            s = inv nz

        suc-cnt : ∀ {i} → t < r i → suc (cnt i t) ≡ cnt i (suc t)
        suc-cnt t<r = ≡.trans (≡.cong suc (cnt-active t<r)) (≡.sym (cnt-active′ t<r))

        go : ∀ i → Dec (t < r i) → Blk i (cnt i (suc t))
        go i (yes t<r) = cast (suc-cnt t<r) (grow i t<r)
        go i (no nl) = cast (≡.sym (cnt-frozen nl)) (blk i)

        blk′ : ∀ i → Blk i (cnt i (suc t))
        blk′ i = go i (t <? r i)

        -- the columns of block i after the step
        ls-go : ∀ i d → (Σ (List Vec) λ p → us ≡ p ++ Blk.ls (blk i)) → Σ (List Vec) λ p → u ∷ us ≡ p ++ Blk.ls (go i d)
        ls-go i (yes t<r) (p , e) = [] ,
          ≡.trans (≡.cong (u ∷_) (≡.trans e (≡.cong (_++ Blk.ls (blk i)) (pre-empty us-len ll e))))
                  (≡.sym (ls-cast (suc-cnt t<r) (grow i t<r)))
          where ll = ≡.trans (Blk.len (blk i)) (cnt-active t<r)
        ls-go i (no nl) (p , e) = u ∷ p ,
          ≡.trans (≡.cong (u ∷_) e) (≡.cong ((u ∷ p) ++_) (≡.sym (ls-cast (≡.sym (cnt-frozen nl)) (blk i))))

        pre′ : ∀ i → Σ (List Vec) λ p → u ∷ us ≡ p ++ Blk.ls (blk′ i)
        pre′ i = ls-go i (t <? r i) (pre i)

    -- The greedy run: columns u₀,…,u_{t-1} and block states for every t.
    run : ∀ t → Run t
    run zero = run0
    run (suc t) = step t (run t)

    -- Once t ≥ rᵢ the block holds exactly its rᵢ rows, and its columns are the first rᵢ columns of the run.
    final : ∀ t i → r i ≤ t → Σ (Blk i (r i)) λ b → Σ (List Vec) λ p → Run.us (run t) ≡ p ++ Blk.ls b
    final t i r≤t = cast e (Run.blk (run t) i) ,
      proj₁ pr , ≡.trans (proj₂ pr) (≡.cong (proj₁ pr ++_) (≡.sym (ls-cast e (Run.blk (run t) i))))
      where e = m≥n⇒m⊓n≡n r≤t
            pr = Run.pre (run t) i
