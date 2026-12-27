{-# OPTIONS --safe --without-K #-}
-- The direct sum of matrices, A ⊕ B = [[A, 0], [0, B]], for blocks of any shape
-- over any semiring.
--
--   by-blocks    two matrices are equal if their four blocks are
--   ⊕-·          (A ⊕ B) · (C ⊕ D) = (A · C) ⊕ (B · D)
--   ⊕-I          I ⊕ I = I
--   ⊕-map, ⊕-zip an entrywise operation that sends zeros to zero commutes with ⊕
--   assoc, unitˡ, unitʳ   up to renaming of indices
--   tensor       ⊕ is a tensor product on the category of matrices
-- The size m + p is a biproduct of m and p: a matrix with m + p rows is
-- determined by its products with `inl` and `inr` (`vcat-unique`), and a matrix
-- with m + p columns by its products with their transposes (`hcat-unique`).
-- References: R. Horn, C. Johnson, Matrix Analysis, 2nd ed., section 0.7;
-- S. Mac Lane, Categories for the Working Mathematician, 2nd ed., chapter VIII,
-- section 2 (biproducts).
open import Algebra.Bundles using (Semiring)
module Matrix.BlockSum {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Data.Fin.Base using (Fin; cast; toℕ; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (toℕ-injective; toℕ-cast; toℕ-↑ˡ; toℕ-↑ʳ; cast-is-id)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Fin.Elimination using (+-elim)
open import Freyd.Presentation R using (_⊞_; ⊞-cong)
open import Matrix.Base R
open import Matrix.BlockCat R
open import Matrix.IdentityBlocks R using (I-ll; I-lr; I-rl; I-rr)
open import Matrix.Resize R using (resize)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
import Shape.Tensor as Tensor

private variable
  m n p q k l : ℕ

infixl 6 _⊕_
_⊕_ : Matrix m n → Matrix p q → Matrix (m ℕ.+ p) (n ℕ.+ q)
_⊕_ {m} {n} {p} {q} A B = vcat (hcat A (O {m} {q})) (hcat (O {p} {n}) B)

------------------------------------------------------------------------
-- Entries

⊕-ll : (A : Matrix m n) (B : Matrix p q) (i : Fin m) (j : Fin n) → (A ⊕ B) (i ↑ˡ p) (j ↑ˡ q) ≡ A i j
⊕-ll {m} {n} {p} {q} A B i j = P.trans (vcat-↑ˡ (hcat A (O {m} {q})) (hcat (O {p} {n}) B) i (j ↑ˡ q)) (hcat-↑ˡ A (O {m} {q}) i j)

⊕-lr : (A : Matrix m n) (B : Matrix p q) (i : Fin m) (j : Fin q) → (A ⊕ B) (i ↑ˡ p) (n ↑ʳ j) ≡ 0#
⊕-lr {m} {n} {p} {q} A B i j = P.trans (vcat-↑ˡ (hcat A (O {m} {q})) (hcat (O {p} {n}) B) i (n ↑ʳ j)) (hcat-↑ʳ A (O {m} {q}) i j)

⊕-rl : (A : Matrix m n) (B : Matrix p q) (i : Fin p) (j : Fin n) → (A ⊕ B) (m ↑ʳ i) (j ↑ˡ q) ≡ 0#
⊕-rl {m} {n} {p} {q} A B i j = P.trans (vcat-↑ʳ (hcat A (O {m} {q})) (hcat (O {p} {n}) B) i (j ↑ˡ q)) (hcat-↑ˡ (O {p} {n}) B i j)

⊕-rr : (A : Matrix m n) (B : Matrix p q) (i : Fin p) (j : Fin q) → (A ⊕ B) (m ↑ʳ i) (n ↑ʳ j) ≡ B i j
⊕-rr {m} {n} {p} {q} A B i j = P.trans (vcat-↑ʳ (hcat A (O {m} {q})) (hcat (O {p} {n}) B) i (n ↑ʳ j)) (hcat-↑ʳ (O {p} {n}) B i j)

by-blocks : ∀ m n {p q} {M N : Matrix (m ℕ.+ p) (n ℕ.+ q)} →
  (∀ i j → M (i ↑ˡ p) (j ↑ˡ q) ≈ N (i ↑ˡ p) (j ↑ˡ q)) → (∀ i j → M (i ↑ˡ p) (n ↑ʳ j) ≈ N (i ↑ˡ p) (n ↑ʳ j)) →
  (∀ i j → M (m ↑ʳ i) (j ↑ˡ q) ≈ N (m ↑ʳ i) (j ↑ˡ q)) → (∀ i j → M (m ↑ʳ i) (n ↑ʳ j) ≈ N (m ↑ʳ i) (n ↑ʳ j)) → M ≋ N
by-blocks m n ll lr rl rr = +-elim m _ (λ i → +-elim n _ (ll i) (lr i)) (λ i → +-elim n _ (rl i) (rr i))

------------------------------------------------------------------------
-- Entrywise operations

⊕-zip : (f : Carrier → Carrier → Carrier) → f 0# 0# ≈ 0# → (A A′ : Matrix m n) (B B′ : Matrix p q) →
  (λ i j → f ((A ⊕ B) i j) ((A′ ⊕ B′) i j)) ≋ (λ i j → f (A i j) (A′ i j)) ⊕ (λ i j → f (B i j) (B′ i j))
⊕-zip {m} {n} {p} {q} f z A A′ B B′ = by-blocks m n
  (λ i j → reflexive (P.trans (P.cong₂ f (⊕-ll A B i j) (⊕-ll A′ B′ i j)) (P.sym (⊕-ll F G i j))))
  (λ i j → trans (reflexive (P.cong₂ f (⊕-lr A B i j) (⊕-lr A′ B′ i j))) (trans z (reflexive (P.sym (⊕-lr F G i j)))))
  (λ i j → trans (reflexive (P.cong₂ f (⊕-rl A B i j) (⊕-rl A′ B′ i j))) (trans z (reflexive (P.sym (⊕-rl F G i j)))))
  (λ i j → reflexive (P.trans (P.cong₂ f (⊕-rr A B i j) (⊕-rr A′ B′ i j)) (P.sym (⊕-rr F G i j))))
  where
  F : Matrix m n
  F i j = f (A i j) (A′ i j)
  G : Matrix p q
  G i j = f (B i j) (B′ i j)

⊕-map : (f : Carrier → Carrier) → f 0# ≈ 0# → (A : Matrix m n) (B : Matrix p q) →
  (λ i j → f ((A ⊕ B) i j)) ≋ (λ i j → f (A i j)) ⊕ (λ i j → f (B i j))
⊕-map f z A B = ⊕-zip (λ x _ → f x) z A A B B

------------------------------------------------------------------------
-- Functor of two arguments

⊕-cong : {A A′ : Matrix m n} {B B′ : Matrix p q} → A ≋ A′ → B ≋ B′ → A ⊕ B ≋ A′ ⊕ B′
⊕-cong {m} {n} {p} {q} e f = vcat-cong (hcat-cong e (≋-refl {A = O {m} {q}})) (hcat-cong (≋-refl {A = O {p} {n}}) f)

⊕-I : I {m} ⊕ I {p} ≋ I
⊕-I {m} {p} = by-blocks m m
  (λ i j → trans (reflexive (⊕-ll (I {m}) (I {p}) i j)) (sym (I-ll p i j)))
  (λ i j → trans (reflexive (⊕-lr (I {m}) (I {p}) i j)) (sym (I-lr p i j)))
  (λ i j → trans (reflexive (⊕-rl (I {m}) (I {p}) i j)) (sym (I-rl p j i)))
  (λ i j → trans (reflexive (⊕-rr (I {m}) (I {p}) i j)) (sym (I-rr m i j)))

private
  zero-· : (X : Matrix k n) → O {m} {k} · X ≋ O
  zero-· {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroˡ _)) (sum-zero k)

⊕-vcat : (A : Matrix m n) (B : Matrix p q) (X : Matrix n k) (Y : Matrix q k) → (A ⊕ B) · vcat X Y ≋ vcat (A · X) (B · Y)
⊕-vcat {m} {n} {p} {q} A B X Y = ≋-trans (vcat-· (hcat A (O {m} {q})) (hcat (O {p} {n}) B) (vcat X Y)) (vcat-cong
  (≋-trans (hcat-vcat A (O {m} {q}) X Y) (λ i j → trans (+-congˡ (zero-· Y i j)) (+-identityʳ _)))
  (≋-trans (hcat-vcat (O {p} {n}) B X Y) (λ i j → trans (+-congʳ (zero-· X i j)) (+-identityˡ _))))

⊕-· : (A : Matrix m n) (B : Matrix p q) (C : Matrix n k) (D : Matrix q l) → (A ⊕ B) · (C ⊕ D) ≋ (A · C) ⊕ (B · D)
⊕-· {m} {n} {p} {q} {k} {l} A B C D = ≋-trans (⊕-vcat A B (hcat C (O {n} {l})) (hcat (O {q} {k}) D)) (vcat-cong
  (≋-trans (·-hcat A C (O {n} {l})) (hcat-cong (≋-refl {A = A · C}) (·-zeroʳ A)))
  (≋-trans (·-hcat B (O {q} {k}) D) (hcat-cong (·-zeroʳ B) (≋-refl {A = B · D}))))

------------------------------------------------------------------------
-- Biproduct

inl : ∀ {m p} → Matrix m (m ℕ.+ p)
inl {m} {p} = hcat (I {m}) (O {m} {p})

inr : ∀ {m p} → Matrix p (m ℕ.+ p)
inr {m} {p} = hcat (O {p} {m}) (I {p})

inl-vcat : (A : Matrix m n) (B : Matrix p n) → inl · vcat A B ≋ A
inl-vcat {m} {n} {p} A B = ≋-trans (hcat-vcat (I {m}) (O {m} {p}) A B)
  (λ i j → trans (+-cong (·-identityˡ A i j) (zero-· B i j)) (+-identityʳ _))

inr-vcat : (A : Matrix m n) (B : Matrix p n) → inr · vcat A B ≋ B
inr-vcat {m} {n} {p} A B = ≋-trans (hcat-vcat (O {p} {m}) (I {p}) A B)
  (λ i j → trans (+-cong (zero-· A i j) (·-identityˡ B i j)) (+-identityˡ _))

-- The rows of a matrix with m + p rows are its products with inl and inr.
vcat-unique : {A : Matrix m n} {B : Matrix p n} (M : Matrix (m ℕ.+ p) n) → inl · M ≋ A → inr · M ≋ B → M ≋ vcat A B
vcat-unique {m} {n} {p} {A} {B} M a b = ≋-trans eta (vcat-cong
  (≋-trans (≋-sym (≋-trans (·-cong (≋-refl {A = inl}) eta) (inl-vcat top bottom))) a)
  (≋-trans (≋-sym (≋-trans (·-cong (≋-refl {A = inr {m}}) eta) (inr-vcat top bottom))) b))
  where
  top : Matrix m n
  top i = M (i ↑ˡ p)
  bottom : Matrix p n
  bottom i = M (m ↑ʳ i)
  eta : M ≋ vcat top bottom
  eta = +-elim m _ (λ i j → reflexive (P.sym (vcat-↑ˡ top bottom i j))) (λ i j → reflexive (P.sym (vcat-↑ʳ top bottom i j)))

pr₁ : ∀ {m p} → Matrix (m ℕ.+ p) m
pr₁ {m} {p} = vcat (I {m}) (O {p} {m})

pr₂ : ∀ {m p} → Matrix (m ℕ.+ p) p
pr₂ {m} {p} = vcat (O {m} {p}) (I {p})

hcat-pr₁ : (A : Matrix m n) (B : Matrix m p) → hcat A B · pr₁ ≋ A
hcat-pr₁ {n = n} {p} A B = ≋-trans (hcat-vcat A B (I {n}) (O {p} {n}))
  (λ i j → trans (+-cong (·-identityʳ A i j) (·-zeroʳ B i j)) (+-identityʳ _))

hcat-pr₂ : (A : Matrix m n) (B : Matrix m p) → hcat A B · pr₂ ≋ B
hcat-pr₂ {n = n} {p} A B = ≋-trans (hcat-vcat A B (O {n} {p}) (I {p}))
  (λ i j → trans (+-cong (·-zeroʳ A i j) (·-identityʳ B i j)) (+-identityˡ _))

hcat-unique : {A : Matrix m n} {B : Matrix m p} (M : Matrix m (n ℕ.+ p)) → M · pr₁ ≋ A → M · pr₂ ≋ B → M ≋ hcat A B
hcat-unique {n = n} {p} M a b = ≋-trans (hcat-eta n p M) (hcat-cong
  (≋-trans (≋-sym (≋-trans (·-cong (hcat-eta n p M) (≋-refl {A = pr₁})) (hcat-pr₁ (lcols n p M) (rcols n p M)))) a)
  (≋-trans (≋-sym (≋-trans (·-cong (hcat-eta n p M) (≋-refl {A = pr₂ {n}})) (hcat-pr₂ (lcols n p M) (rcols n p M)))) b))

------------------------------------------------------------------------
-- Associativity and units

module _ {m n p : ℕ} where
  private
    e = P.sym (ℕ.+-assoc m n p)

  cast-l : ∀ i → cast e (i ↑ˡ (n ℕ.+ p)) ≡ (i ↑ˡ n) ↑ˡ p
  cast-l i = toℕ-injective (P.trans (toℕ-cast e _) (P.trans (toℕ-↑ˡ i _)
    (P.sym (P.trans (toℕ-↑ˡ (i ↑ˡ n) p) (toℕ-↑ˡ i n)))))

  cast-rl : ∀ j → cast e (m ↑ʳ (j ↑ˡ p)) ≡ (m ↑ʳ j) ↑ˡ p
  cast-rl j = toℕ-injective (P.trans (toℕ-cast e _) (P.trans (toℕ-↑ʳ m _) (P.trans (P.cong (m ℕ.+_) (toℕ-↑ˡ j p))
    (P.sym (P.trans (toℕ-↑ˡ (m ↑ʳ j) p) (toℕ-↑ʳ m j))))))

  cast-rr : ∀ k → cast e (m ↑ʳ (n ↑ʳ k)) ≡ (m ℕ.+ n) ↑ʳ k
  cast-rr k = toℕ-injective (P.trans (toℕ-cast e _) (P.trans (toℕ-↑ʳ m _) (P.trans (P.cong (m ℕ.+_) (toℕ-↑ʳ n k))
    (P.sym (P.trans (toℕ-↑ʳ (m ℕ.+ n) k) (ℕ.+-assoc m n (toℕ k)))))))

assoc : ∀ {m m′ n n′ p p′} (A : Matrix m m′) (B : Matrix n n′) (C : Matrix p p′) →
  resize (P.sym (ℕ.+-assoc m n p)) (P.sym (ℕ.+-assoc m′ n′ p′)) ((A ⊕ B) ⊕ C) ≋ A ⊕ (B ⊕ C)
assoc {m} {m′} {n} {n′} {p} {p′} A B C = by-blocks m m′
  (λ i j → at (cast-l i) (cast-l j) (P.trans (⊕-ll AB C _ _) (⊕-ll A B i j)) (⊕-ll A BC i j))
  (λ i → +-elim n′ _
    (λ j → at (cast-l i) (cast-rl {m′} j) (P.trans (⊕-ll AB C _ _) (⊕-lr A B i j)) (⊕-lr A BC i _))
    (λ j → at (cast-l i) (cast-rr {m′} j) (⊕-lr AB C _ j) (⊕-lr A BC i _)))
  (λ i j → +-elim n (λ i → resize e e′ (AB ⊕ C) (m ↑ʳ i) (j ↑ˡ _) ≈ (A ⊕ BC) (m ↑ʳ i) (j ↑ˡ _))
    (λ i → at (cast-rl {m} i) (cast-l j) (P.trans (⊕-ll AB C _ _) (⊕-rl A B i j)) (⊕-rl A BC _ j))
    (λ i → at (cast-rr {m} i) (cast-l j) (⊕-rl AB C i _) (⊕-rl A BC _ j)) i)
  (+-elim n _
    (λ i → +-elim n′ _
      (λ j → at (cast-rl {m} i) (cast-rl {m′} j) (P.trans (⊕-ll AB C _ _) (⊕-rr A B i j)) (P.trans (⊕-rr A BC _ _) (⊕-ll B C i j)))
      (λ j → at (cast-rl {m} i) (cast-rr {m′} j) (⊕-lr AB C _ j) (P.trans (⊕-rr A BC _ _) (⊕-lr B C i j))))
    (λ i → +-elim n′ _
      (λ j → at (cast-rr {m} i) (cast-rl {m′} j) (⊕-rl AB C i _) (P.trans (⊕-rr A BC _ _) (⊕-rl B C i j)))
      (λ j → at (cast-rr {m} i) (cast-rr {m′} j) (⊕-rr AB C i j) (P.trans (⊕-rr A BC _ _) (⊕-rr B C i j)))))
  where
  AB = A ⊕ B
  BC = B ⊕ C
  e = P.sym (ℕ.+-assoc m n p)
  e′ = P.sym (ℕ.+-assoc m′ n′ p′)
  at : ∀ {x x′ y y′ v} → cast e x ≡ x′ → cast e′ y ≡ y′ → (AB ⊕ C) x′ y′ ≡ v → (A ⊕ BC) x y ≡ v →
    resize e e′ (AB ⊕ C) x y ≈ (A ⊕ BC) x y
  at r s u v = reflexive (P.trans (P.cong₂ (AB ⊕ C) r s) (P.trans u (P.sym v)))

unitˡ : (A : Matrix m n) → resize P.refl P.refl (I {0} ⊕ A) ≋ A
unitˡ A i j = reflexive (P.trans (P.cong₂ (I {0} ⊕ A) (cast-is-id P.refl i) (cast-is-id P.refl j)) (⊕-rr (I {0}) A i j))

unitʳ : (A : Matrix m n) → resize (P.sym (ℕ.+-identityʳ m)) (P.sym (ℕ.+-identityʳ n)) (A ⊕ I {0}) ≋ A
unitʳ A i j = reflexive (P.trans (P.cong₂ (A ⊕ I {0}) (left i) (left j)) (⊕-ll A (I {0}) i j))
  where
  left : ∀ {m} (i : Fin m) → cast (P.sym (ℕ.+-identityʳ m)) i ≡ i ↑ˡ 0
  left i = toℕ-injective (P.trans (toℕ-cast _ i) (P.sym (toℕ-↑ˡ i 0)))

tensor : Tensor.IsTensor {Hom = Matrix} {_⊗₀_ = ℕ._+_} {unit = 0} _≋_ I _·_ _⊕_
  (resize P.refl P.refl)
  (λ {a} {b} {c} {d} {e} {f} → resize (P.sym (ℕ.+-assoc a b c)) (P.sym (ℕ.+-assoc d e f)))
tensor = record
  { ⊗-cong  = ⊕-cong
  ; ⊗-id    = λ {a} {b} → ⊕-I {a} {b}
  ; ⊗-⨾     = ⊕-·
  ; ρ-cong  = λ e i j → e _ _
  ; α-cong  = λ e i j → e _ _
  ; ⊗-unit  = unitˡ
  ; ⊗-assoc = assoc
  }
