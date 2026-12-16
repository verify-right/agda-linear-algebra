{-# OPTIONS --safe --without-K #-}
-- Relative dimension of row spaces over a finite field 𝔽_q:
--   rel(A, B) = rank [B;A] − rank B  ( = dim(A + B) − dim B = dim A − dim(A ∩ B) ),
-- stated additively to avoid truncated subtraction.
--   * `rel-zero`:  rel(A,B) = 0 (rank [B;A] ≤ rank B) ⇔ rows of A are combinations of rows of B (`RankSubspace`);
--   * `rel-triangle`: rel(A,C) ≤ rel(A,B) + rel(B,C), i.e. rank [C;A] + rank B ≤ rank [B;A] + rank [C;B],
--     from monotonicity (ker [[A;C];B] ⊆ ker [C;A]) and submodularity (`RankSubmodular.submodular`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankRelative {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_+_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-monoˡ-≤; +-cancelʳ-≤; +-assoc; +-comm)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM; stack-kernel; factors⇒rank; rank⇒factors)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (submodular)

rel-zero : ∀ {a b n} (A : Matrix a n) (B : Matrix b n) → (Solve.rank (stackM B A) ≤ Solve.rank B) ⇔ Factors A B
rel-zero A B = mk⇔ (rank⇒factors B A) (factors⇒rank B A)

private
  -- nullity form ⇒ rank form, for matrices with the same number n of columns.
  flip : ∀ {n} a b c d νa νb νc νd → a + νa ≡ n → b + νb ≡ n → c + νc ≡ n → d + νd ≡ n →
    νa + νb ≤ νc + νd → c + d ≤ a + b
  flip {n} a b c d νa νb νc νd ea eb ec ed le = +-cancelʳ-≤ (νa + νb) (c + d) (a + b)
    (≤-trans (+-monoʳ′ (c + d) le)
      (≤-reflexive (trans (shuffle2 c d νc νd) (trans (cong₂ _+_ ec ed) (trans (cong₂ _+_ (sym ea) (sym eb)) (shuffle3 a νa b νb))))))
    where
    +-monoʳ′ : ∀ x {y z} → y ≤ z → x + y ≤ x + z
    +-monoʳ′ x le = Data.Nat.Properties.+-monoʳ-≤ x le
      where import Data.Nat.Properties
    -- (a + b) + (c + d) ≡ (a + c) + (b + d).
    middle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    middle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d))
      (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))
    shuffle2 : ∀ c d x y → (c + d) + (x + y) ≡ (c + x) + (d + y)
    shuffle2 = middle
    shuffle3 : ∀ a x b y → (a + x) + (b + y) ≡ (a + b) + (x + y)
    shuffle3 = middle

-- Triangle inequality: rel(A,C) ≤ rel(A,B) + rel(B,C).
rel-triangle : ∀ {a b c n} (A : Matrix a n) (B : Matrix b n) (C : Matrix c n) →
  Solve.rank (stackM C A) + Solve.rank B ≤ Solve.rank (stackM B A) + Solve.rank (stackM C B)
rel-triangle A B C = ≤-trans (+-monoˡ-≤ (Solve.rank B) mono) sub
  where
  big = stackM (stackM A C) B
  -- rank [C;A] ≤ rank [[A;C];B]: ker [[A;C];B] ⊆ ker [C;A].
  mono : Solve.rank (stackM C A) ≤ Solve.rank big
  mono = +-cancelʳ-≤ (Solve.nullity (stackM C A)) _ _
    (≤-trans (≤-reflexive (trans (Solve.rank-nullity (stackM C A)) (sym (Solve.rank-nullity big))))
      (Data.Nat.Properties.+-monoʳ-≤ (Solve.rank big) (nullity-mono big (stackM C A) inc)))
    where
    import Data.Nat.Properties
    inc : ∀ v → Kernel big v → Kernel (stackM C A) v
    inc v k = let (kac , _) = Equivalence.to (stack-kernel (stackM A C) B v) k
                  (ka , kc) = Equivalence.to (stack-kernel A C v) kac
              in Equivalence.from (stack-kernel C A v) (kc , ka)
  -- Submodularity in rank form: rank [[A;C];B] + rank B ≤ rank [A;B] + rank [C;B]; and rank [A;B] = rank [B;A].
  sub : Solve.rank big + Solve.rank B ≤ Solve.rank (stackM B A) + Solve.rank (stackM C B)
  sub = flip (Solve.rank (stackM B A)) (Solve.rank (stackM C B)) (Solve.rank big) (Solve.rank B)
             (Solve.nullity (stackM B A)) (Solve.nullity (stackM C B)) (Solve.nullity big) (Solve.nullity B)
             (Solve.rank-nullity (stackM B A)) (Solve.rank-nullity (stackM C B)) (Solve.rank-nullity big) (Solve.rank-nullity B)
             (≤-trans (≤-reflexive (cong (_+ Solve.nullity (stackM C B)) (swap B A))) (submodular A C B))
    where
    swap : ∀ {x y n} (X : Matrix x n) (Y : Matrix y n) → Solve.nullity (stackM X Y) ≡ Solve.nullity (stackM Y X)
    swap X Y = same-kernel (stackM X Y) (stackM Y X)
      (λ v k → let (kx , ky) = Equivalence.to (stack-kernel X Y v) k in Equivalence.from (stack-kernel Y X v) (ky , kx))
      (λ v k → let (ky , kx) = Equivalence.to (stack-kernel Y X v) k in Equivalence.from (stack-kernel X Y v) (kx , ky))
      where open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (same-kernel)
