{-# OPTIONS --safe --without-K #-}
-- Every idempotent matrix over a discrete field splits through a free module.
--
-- If E ∙ E = E over a field F with decidable equality, there are i : n × r and p : r × n with
-- p ∙ i = I and i ∙ p = E (r = nullity (I - E) = rank E).  F is arbitrary: no finiteness, no counting.
-- Proof.  For idempotent E the image of E is the kernel of H = I - E (x = E x iff H x = 0).
-- `LinearAlgebra.Elimination.Solve H` parametrises this kernel by F^r (`generate`, with matrix N =
-- `LinearAlgebra.EncodeLinear.matrix` and inverse `coordinates`).  Take i = N and p c j = coordinates (column j of E) c.
--   i ∙ p = E      because every column of E lies in ker H and `reconstruct` inverts `coordinates` there;
--   p ∙ i = I      because every column of N lies in ker H, so E fixes it, `coordinates` is linear
--                  (`project-dot`) and `coordinates ∘ generate = id` (`unique`).
-- This generalises `Matrix.SplitIdempotentFiniteField`, whose proof used rank factorisation and counting.
-- Over ℤ/6 (not a field) the statement fails (`Matrix.SplitIdempotentRankOne`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; ∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Matrix.SplitIdempotentField {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟ᴬ_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Data.Nat.Base using (zero; suc)
import Data.Fin.Base as Fin
import Data.Integer.Base as ℤ
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Functional using (tail)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟ᴬ_ inverse
open import LinearAlgebra.EncodeLinear isField _≟ᴬ_ inverse using (matrix; encode-matrix)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; zeroˡ; zeroʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_; con)

------------------------------------------------------------------------
-- Matrix product, equality and identity (same definitions as in `LinearAlgebra.ImageCount`, `TensorKernel`, `RankTranspose`)

_∙_ : ∀ {m n p} → Matrix m n → Matrix n p → Matrix m p
(M ∙ N) i k = dot (M i) (λ j → N j k)

_≈_ : ∀ {m n} → Matrix m n → Matrix m n → Set
M ≈ N = ∀ i j → M i j ≡ N i j

Id : ∀ k → Matrix k k
Id k i j = if does (i ≟ j) then 1# else 0#

dot-row : ∀ {n} (l : Fin n) (x : Row n) → dot (Id n l) x ≡ x l
dot-row {suc n} Fin.zero x = trans (cong₂ _+_ (*-identityˡ _) (trans (sum-cong-≋ {n} (λ j → zeroˡ _)) (zeros n))) (+-identityʳ _)
dot-row {suc n} (Fin.suc l) x = trans (cong₂ _+_ (zeroˡ _) (dot-row l (tail x))) (+-identityˡ _)

dot-col : ∀ {n} (r : Row n) (l : Fin n) → dot r (λ j → Id n j l) ≡ r l
dot-col {suc n} r Fin.zero = trans (cong₂ _+_ (*-identityʳ _) (trans (sum-cong-≋ {n} (λ j → zeroʳ _)) (zeros n))) (+-identityʳ _)
dot-col {suc n} r (Fin.suc l) = trans (cong₂ _+_ (zeroʳ _) (dot-col (tail r) l)) (+-identityˡ _)

------------------------------------------------------------------------
-- `project` commutes with applying a matrix: coordinates (M v) = (coordinates of the columns of M) · v

project-dot : ∀ {n m} (ε : Echelon n) (M : Matrix n m) (v : Row m) (c : Fin (free-count ε)) →
  project ε (λ l → dot (M l) v) c ≡ dot (λ j → project ε (λ l → M l j) c) v
project-dot end M v ()
project-dot (free ε) M v Fin.zero = refl
project-dot (free ε) M v (Fin.suc c) = project-dot ε (λ l → M (Fin.suc l)) v c
project-dot (pivot r ε) M v c = project-dot ε (λ l → M (Fin.suc l)) v c

------------------------------------------------------------------------
-- The image of an idempotent E is ker (I - E)

module _ {n} (E : Matrix n n) where
  H : Matrix n n
  H a l = Id n a l + (- 1# * E a l)

  dot-H : ∀ a x → dot (H a) x ≡ x a + (- 1# * dot (E a) x)
  dot-H a x = trans (dot-add (Id n a) (λ l → - 1# * E a l) x) (cong₂ _+_ (dot-row a x) (dot-scale (- 1#) (E a) x))

  fixed→kernel : ∀ x → (∀ a → dot (E a) x ≡ x a) → Kernel H x
  fixed→kernel x f a = trans (dot-H a x)
    (trans (cong (λ t → x a + (- 1# * t)) (f a))
           (solve 1 (λ t → t :+ (:- con (ℤ.+ 1) :* t) := con (ℤ.+ 0)) refl (x a)))

  kernel→fixed : ∀ x → Kernel H x → ∀ a → dot (E a) x ≡ x a
  kernel→fixed x k a = trans (solve 2 (λ s t → s := (s :+ :- con (ℤ.+ 1) :* t) :+ t) refl s t)
    (trans (cong (_+ t) (trans (solve 2 (λ s t → s :+ :- con (ℤ.+ 1) :* t := :- con (ℤ.+ 1) :* (t :+ :- con (ℤ.+ 1) :* s)) refl s t)
                               (trans (cong (- 1# *_) h) (zeroʳ _))))
           (+-identityˡ t))
    where
    s = dot (E a) x
    t = x a
    h : t + (- 1# * s) ≡ 0#
    h = trans (sym (dot-H a x)) (k a)

------------------------------------------------------------------------
-- Theorem. Idempotents over a discrete field split.

split-idempotent : ∀ {n} (E : Matrix n n) → (E ∙ E) ≈ E →
  Σ ℕ λ r → Σ (Matrix n r) λ i → Σ (Matrix r n) λ p → (p ∙ i) ≈ Id r × (i ∙ p) ≈ E
split-idempotent {n} E idem = Solve.nullity (H E) , matrix ε , p , pi , ip
  where
  open Solve (H E) using () renaming (e to ε; generate to gen; coordinates to coord; sound to gen-sound; reconstruct to gen-reconstruct; unique to gen-unique)
  p = λ c j → project ε (λ l → E l j) c

  column-kernel : ∀ j → Kernel (H E) (λ l → E l j)
  column-kernel j = fixed→kernel E _ (λ a → idem a j)

  ip : (matrix ε ∙ p) ≈ E
  ip l j = trans (sym (encode-matrix ε (project ε (λ l′ → E l′ j)) l)) (gen-reconstruct _ (column-kernel j) l)

  pi : (p ∙ matrix ε) ≈ Id _
  pi c d = trans (sym (project-dot ε E v c))
          (trans (project-cong ε (kernel→fixed E v v-kernel) c)
          (trans (project-cong ε v-gen c) (gen-unique u c)))
    where
    u = λ c′ → Id _ c′ d
    v = λ l → matrix ε l d
    v-gen : v ≐ gen u
    v-gen l = sym (trans (encode-matrix ε u l) (dot-col (matrix ε l) d))
    v-kernel : Kernel (H E) v
    v-kernel a = trans (dot-cong (H E a) v-gen) (gen-sound u a)
