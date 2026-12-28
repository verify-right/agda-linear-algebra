{-# OPTIONS --safe --without-K #-}
-- Submodularity of rank over a finite field 𝔽_q (in nullity form):
--   nullity [A;B] + nullity [C;B] ≤ nullity [[A;C];B] + nullity B,
-- equivalently rank [A;C;B] + rank B ≤ rank [A;B] + rank [C;B], i.e. dim(U + W) + dim(U ∩ W) ≥ dim U + dim W
-- for the row spaces.  Proof without a subspace-sum count:
--   * `restrict`: with F the kernel generators of B, nullity [X;B] = nullity (X·F)
--     (the kernel of [X;B] is parametrised by F·K(X·F), checked by `KernelDimension.kernel-nullity`);
--   * `stacked-bound`: for B = 0 this reads nullity A′ + nullity C′ ≤ nullity [A′;C′] + m, which follows from
--     nullity [A′;C′] = nullity (A′·K C′), rank + nullity, and rank (A′·K C′) ≤ rank A′ (`ImageCount.rank-productʳ`).
-- Classical counterpart: Grassmann's formula dim(U+W) + dim(U∩W) = dim U + dim W (Axler, Linear Algebra Done Right,
-- 3rd ed., 2.43); here only the inequality needed for submodularity is proved.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankSubmodular {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_+_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-monoʳ-≤; +-monoˡ-≤; +-assoc; +-comm)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open CommutativeRing Field using (0#)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congʳ; ∙-congˡ; Id-left; zero-left)
open import LinearAlgebra.KernelBasis isField inverse nontrivial
  using (K; Coord; kernel-generators; coordinates-of-generators; generators-span)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (kernel-nullity)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel)
open import Matrix.Concat using (vcat)

private
  -- A vector as a one-column matrix: dot (A i) x = (A ∙ col x) i 0 definitionally.
  col : ∀ {n} → Row n → Matrix n 1
  col x j _ = x j

  -- dot ((A ∙ B) i) x ≡ dot (A i) (B x).
  dot-assoc : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) (x : Row p) i →
    dot ((A ∙ B) i) x ≡ dot (A i) (λ j → dot (B j) x)
  dot-assoc A B x i = ∙-assoc A B (col x) i Fin.zero
    where import Data.Fin.Base as Fin

-- Equal kernels have equal nullity.
same-kernel : ∀ {a b n} (H₁ : Matrix a n) (H₂ : Matrix b n) →
  (∀ x → Kernel H₁ x → Kernel H₂ x) → (∀ x → Kernel H₂ x → Kernel H₁ x) → Solve.nullity H₁ ≡ Solve.nullity H₂
same-kernel H₁ H₂ to from = kernel-nullity H₁ (K H₂) (Coord H₂)
  (λ i k → from (λ j → K H₂ j k) (λ i′ → kernel-generators H₂ i′ k) i)
  (coordinates-of-generators H₂)
  (λ x k₁ → generators-span H₂ x (to x k₁))

-- nullity [X;B] = nullity (X · F) for F the kernel generators of B.
restrict : ∀ {p b n} (X : Matrix p n) (B : Matrix b n) → Solve.nullity (vcat X B) ≡ Solve.nullity (X ∙ K B)
restrict X B = kernel-nullity (vcat X B) (F ∙ E′) (D′ ∙ C) HE DE span
  where
  F = K B
  C = Coord B
  E′ = K (X ∙ F)
  D′ = Coord (X ∙ F)

  HE : ∀ i k → (vcat X B ∙ (F ∙ E′)) i k ≡ 0#
  HE i k = Equivalence.from (stack-kernel X B (λ j → (F ∙ E′) j k))
    ( (λ x → trans (sym (∙-assoc X F E′ x k)) (kernel-generators (X ∙ F) x k))
    , (λ y → trans (sym (∙-assoc B F E′ y k)) (zero-left E′ (kernel-generators B) y k)) ) i

  DE : ∀ i k → ((D′ ∙ C) ∙ (F ∙ E′)) i k ≡ Id _ i k
  DE = ≈-trans (∙-assoc D′ C (F ∙ E′)) (≈-trans (∙-congʳ D′ (≈-sym (∙-assoc C F E′)))
         (≈-trans (∙-congʳ D′ (∙-congˡ E′ (coordinates-of-generators B))) (≈-trans (∙-congʳ D′ (Id-left E′)) (coordinates-of-generators (X ∙ F)))))

  span : ∀ x → Kernel (vcat X B) x → ∀ j → dot ((F ∙ E′) j) (λ i → dot ((D′ ∙ C) i) x) ≡ x j
  span x kx j = trans (dot-cong ((F ∙ E′) j) (λ i → dot-assoc D′ C x i))
    (trans (dot-assoc F E′ (λ i → dot (D′ i) y) j)
      (trans (dot-cong (F j) (λ c → generators-span (X ∙ F) y ky c)) (generators-span B x kB j)))
    where
    kX = proj₁ (Equivalence.to (stack-kernel X B x) kx)
    kB = proj₂ (Equivalence.to (stack-kernel X B x) kx)
    y : Row _
    y c = dot (C c) x
    ky : Kernel (X ∙ F) y
    ky i = trans (dot-assoc X F y i) (trans (dot-cong (X i) (generators-span B x kB)) (kX i))

-- The case B = 0: nullity A′ + nullity C′ ≤ nullity H + m whenever ker H = ker A′ ∩ ker C′.
stacked-bound : ∀ {p t u m} (A′ : Matrix p m) (C′ : Matrix t m) (H : Matrix u m) →
  (∀ x → Kernel H x → Kernel A′ x × Kernel C′ x) → (∀ x → Kernel A′ x → Kernel C′ x → Kernel H x) →
  Solve.nullity A′ + Solve.nullity C′ ≤ Solve.nullity H + m
stacked-bound {m = m} A′ C′ H out inn =
  ≤-trans (+-monoʳ-≤ νA (≤-trans (≤-reflexive (sym (Solve.rank-nullity P))) (+-monoˡ-≤ (Solve.nullity P) (Product.rank-productʳ A′ (K C′)))))
    (≤-reflexive (trans (sym (+-assoc νA _ _)) (trans (cong (_+ Solve.nullity P) (trans (+-comm νA _) (Solve.rank-nullity A′)))
      (trans (+-comm m _) (cong (_+ m) (sym νH≡νP))))))
  where
  νA = Solve.nullity A′
  P = A′ ∙ K C′
  νH≡νP : Solve.nullity H ≡ Solve.nullity P
  νH≡νP = trans (same-kernel H (vcat A′ C′)
                  (λ x kh → Equivalence.from (stack-kernel A′ C′ x) (out x kh))
                  (λ x ks → let (ka , kc) = Equivalence.to (stack-kernel A′ C′ x) ks in inn x ka kc))
                (restrict A′ C′)

-- Submodularity: nullity [A;B] + nullity [C;B] ≤ nullity [[A;C];B] + nullity B.
submodular : ∀ {a c b n} (A : Matrix a n) (C : Matrix c n) (B : Matrix b n) →
  Solve.nullity (vcat A B) + Solve.nullity (vcat C B) ≤ Solve.nullity (vcat (vcat A C) B) + Solve.nullity B
submodular A C B = ≤-trans (≤-reflexive (cong₂ _+_ (restrict A B) (restrict C B)))
  (≤-trans (stacked-bound (A ∙ F) (C ∙ F) (vcat A C ∙ F) out inn)
    (≤-reflexive (cong (_+ Solve.nullity B) (sym (restrict (vcat A C) B)))))
  where
  F = K B
  out : ∀ y → Kernel (vcat A C ∙ F) y → Kernel (A ∙ F) y × Kernel (C ∙ F) y
  out y k = let (ka , kc) = Equivalence.to (stack-kernel A C (λ j → dot (F j) y)) (λ i → trans (sym (dot-assoc (vcat A C) F y i)) (k i))
            in (λ i → trans (dot-assoc A F y i) (ka i)) , (λ i → trans (dot-assoc C F y i) (kc i))
  inn : ∀ y → Kernel (A ∙ F) y → Kernel (C ∙ F) y → Kernel (vcat A C ∙ F) y
  inn y ka kc i = trans (dot-assoc (vcat A C) F y i)
    (Equivalence.from (stack-kernel A C (λ j → dot (F j) y))
      ((λ i′ → trans (sym (dot-assoc A F y i′)) (ka i′)) , (λ i′ → trans (sym (dot-assoc C F y i′)) (kc i′))) i)
