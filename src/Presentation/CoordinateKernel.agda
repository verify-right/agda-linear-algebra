{-# OPTIONS --safe --without-K #-}
-- Coordinate subspaces and the realizability of permutation rank tables.
--
-- diag mask · x = 0 says x vanishes on the masked coordinates; its nullity is the number of unmasked coordinates
-- (`nullity-diag`). For a map u on coordinates, the coordinate flags F_i = {x | x_a = 0 for a < i} and
-- G_j = {x | x_a = 0 for u a < j} therefore have dim(F_i ∩ G_j) = #{a | i ≤ a, j ≤ u a} (`coordinate-flags`):
-- every permutation rank table is realized by a pair of flags.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.CoordinateKernel {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _^_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; module Equivalence; mk⇔)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.FinSumSupport ℕP.+-0-monoid as Support
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋; sum-replicate-zero)
open import Fin.InjectiveSum using () renaming (Σ-const to sum-const)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; module Solve)
open import LinearAlgebra.KernelCount isField inverse using (Σrow; #; kernel?; kernel-count; #-cong)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row)
open import Presentation.Image isField inverse nontrivial using (dot-zeroRow)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-congˡ)
open CommutativeRing Field using (0#)

diag : ∀ {n} → (Fin n → Bool) → Matrix n n
diag mask a b = if mask a then Id _ a b else 0#

Vanish : ∀ {n} → (Fin n → Bool) → Row n → Set
Vanish mask x = ∀ a → mask a ≡ true → x a ≡ 0#

diag-kernel : ∀ {n} (mask : Fin n → Bool) (x : Row n) → Kernel (diag mask) x ⇔ Vanish mask x
diag-kernel {n} mask x = mk⇔ to from
  where
  to : Kernel (diag mask) x → Vanish mask x
  to k a e = trans (sym (trans (dot-congˡ (diag mask a) (Id n a) x (λ b → cong (λ m → if m then Id n a b else 0#) e)) (dot-row a x))) (k a)
  from : Vanish mask x → Kernel (diag mask) x
  from v a = go (mask a) refl
    where
    go : ∀ m → mask a ≡ m → dot (diag mask a) x ≡ 0#
    go true e = trans (dot-congˡ (diag mask a) (Id n a) x (λ b → cong (λ m → if m then Id n a b else 0#) e)) (trans (dot-row a x) (v a e))
    go false e = dot-zeroRow (diag mask a) x (λ b → cong (λ m → if m then Id n a b else 0#) e)

vanish? : ∀ {n} (mask : Fin n → Bool) (x : Row n) → Dec (Vanish mask x)
vanish? mask x with kernel? (diag mask) x
... | yes k = yes (Equivalence.to (diag-kernel mask x) k)
... | no ¬k = no (λ v → ¬k (Equivalence.from (diag-kernel mask x) v))

free : ∀ {n} → (Fin n → Bool) → ℕ
free mask = sum (λ a → if mask a then 0 else 1)

-- # of vectors vanishing on the mask is q^free.
vanish-count : ∀ n (mask : Fin n → Bool) → # (vanish? mask) ≡ q ^ free mask
vanish-count zero mask with vanish? mask (λ ())
... | yes _ = refl
... | no ¬v = ⊥-elim (¬v (λ ()))
vanish-count (suc n) mask = go (mask Fin.zero) refl
  where
  rest = λ (a : Fin n) → mask (Fin.suc a)
  ind : Row (suc n) → ℕ
  ind x = if does (vanish? mask x) then 1 else 0
  slice : Fin q → ℕ
  slice a = Σrow (λ y → ind (cons a y))
  IH : # (vanish? rest) ≡ q ^ free rest
  IH = vanish-count n rest

  -- A slice is # (vanish? rest) if the head is allowed, 0 otherwise.
  allowed : ∀ a → (mask Fin.zero ≡ true → a ≡ 0#) → slice a ≡ # (vanish? rest)
  allowed a h = #-cong (λ y → vanish? mask (cons a y)) (vanish? rest)
    (λ y → mk⇔ (λ v b e → v (Fin.suc b) e) (λ v → λ { Fin.zero e → h e ; (Fin.suc b) e → v b e }))

  forbidden : ∀ a → mask Fin.zero ≡ true → a ≢ 0# → slice a ≡ 0
  forbidden a e ne = trans (#-cong (λ y → vanish? mask (cons a y)) (λ y → no-vec y) (λ y → mk⇔ (λ v → ne (v Fin.zero e)) (λ ()))) (zero-count n)
    where
    open import Data.Empty using (⊥)
    no-vec : Row n → Dec ⊥
    no-vec _ = no (λ ())
    zero-count : ∀ k → Σrow {k} (λ _ → 0) ≡ 0
    zero-count zero = refl
    zero-count (suc k) = trans (sum-cong-≋ {q} (λ _ → zero-count k)) (sum-replicate-zero q)

  one-hit : ∀ {k} (z : Fin k) (c : ℕ) (f : Fin k → ℕ) → f z ≡ c → (∀ a → a ≢ z → f a ≡ 0) → sum {k} f ≡ c
  one-hit z c f hz h0 = trans (Support.sum-single f z h0) hz

  go : ∀ m → mask Fin.zero ≡ m → sum {q} slice ≡ q ^ free mask
  go true e = trans (one-hit 0# (# (vanish? rest)) slice (allowed 0# (λ _ → refl)) (λ a ne → forbidden a e ne))
    (trans IH (cong (q ^_) (sym (cong (λ m → (if m then 0 else 1) + free rest) e))))
  go false e = trans (sum-cong-≋ {q} (λ a → allowed a (λ t → ⊥-elim (false≢true (trans (sym e) t)))))
    (trans (sum-const q (# (vanish? rest))) (trans (cong (q *_) IH) (cong (q ^_) (sym (cong (λ m → (if m then 0 else 1) + free rest) e)))))
    where
    false≢true : false ≢ true
    false≢true ()

private
  two≤ : ∀ {k} (x y : Fin k) → x ≢ y → 1 < k
  two≤ {suc zero} Fin.zero Fin.zero ne = ⊥-elim (ne refl)
  two≤ {suc (suc k)} _ _ _ = s≤s (s≤s z≤n)

  pow-injective : 1 < q → ∀ m n → q ^ m ≡ q ^ n → m ≡ n
  pow-injective h m n e with ℕP.<-cmp m n
  ... | tri< m<n _ _ = ⊥-elim (ℕP.<-irrefl e (ℕP.^-monoʳ-< q h m<n))
  ... | tri≈ _ r _ = r
  ... | tri> _ _ n<m = ⊥-elim (ℕP.<-irrefl (sym e) (ℕP.^-monoʳ-< q h n<m))

nullity-of-vanish : ∀ {p n} (H : Matrix p n) (mask : Fin n → Bool) → (∀ x → Kernel H x ⇔ Vanish mask x) → Solve.nullity H ≡ free mask
nullity-of-vanish H mask eq = pow-injective (two≤ 𝟘 𝟙 (λ e → nontrivial (sym e))) _ _
  (trans (sym (kernel-count H)) (trans (#-cong (kernel? H) (vanish? mask) eq) (vanish-count _ mask)))

nullity-diag : ∀ {n} (mask : Fin n → Bool) → Solve.nullity (diag mask) ≡ free mask
nullity-diag mask = nullity-of-vanish (diag mask) mask (diag-kernel mask)

-- Two coordinate constraints together: the union of the masks.
nullity-stack : ∀ {n} (M N : Fin n → Bool) → Solve.nullity (vcat (diag M) (diag N)) ≡ free (λ a → M a ∨ N a)
nullity-stack M N = nullity-of-vanish (vcat (diag M) (diag N)) (λ a → M a ∨ N a) (λ x → mk⇔ (to x) (from x))
  where
  to : ∀ x → Kernel (vcat (diag M) (diag N)) x → Vanish (λ a → M a ∨ N a) x
  to x k a e with Equivalence.to (stack-kernel (diag M) (diag N) x) k
  ... | km , kn = go (M a) refl
    where
    go : ∀ m → M a ≡ m → x a ≡ 0#
    go true em = Equivalence.to (diag-kernel M x) km a em
    go false em = Equivalence.to (diag-kernel N x) kn a (trans (sym (cong (_∨ N a) em)) e)
  from : ∀ x → Vanish (λ a → M a ∨ N a) x → Kernel (vcat (diag M) (diag N)) x
  from x v = Equivalence.from (stack-kernel (diag M) (diag N) x)
    ( Equivalence.from (diag-kernel M x) (λ a e → v a (cong (_∨ N a) e))
    , Equivalence.from (diag-kernel N x) (λ a e → v a (trans (cong (M a ∨_) e) (∨-true (M a)))) )
    where
    ∨-true : ∀ b → b ∨ true ≡ true
    ∨-true true = refl
    ∨-true false = refl

-- Coordinate flags realize the rank table of any map u: dim(F_i ∩ G_j) = #{a | i ≤ a and j ≤ u a}.
below : ∀ {n} → (Fin n → ℕ) → ℕ → Fin n → Bool
below f i a = does (f a ℕP.<? i)

coordinate-flags : ∀ {n} (u : Fin n → ℕ) i j →
  Solve.nullity (vcat (diag (below toℕ i)) (diag (below u j))) ≡ free (λ a → below toℕ i a ∨ below u j a)
coordinate-flags u i j = nullity-stack (below toℕ i) (below u j)
