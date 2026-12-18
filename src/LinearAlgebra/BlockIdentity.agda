{-# OPTIONS --safe --without-K #-}
-- Block calculus for matrices indexed by Fin (a + b): column concatenation, the identity in blocks, and case analysis.
--
-- `catC A B` puts the columns of A : n × a before those of B : n × b. For `stackM` (rows) the products with `catC` split
-- into four blocks (`stack-cat-LL`, …). `Id-LL`, `Id-RR` and `Id-LR`, `Id-RL` give the blocks of I_{a+b}.
-- `block-cases` reduces a statement about all i, j : Fin (a+b) to the four block statements.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.BlockIdentity {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_; splitAt; join; toℕ)
import Data.Fin.Properties as FP
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import Counting.Finite using (does-⇔)
open CommutativeRing Field using (0#; 1#)

-- Columns A | B.
catC : ∀ {n a b} → Matrix n a → Matrix n b → Matrix n (a + b)
catC {a = a} A B i j = [ A i , B i ] (splitAt a j)

private
  Id-cong : ∀ {n m} {i j : Fin n} {k l : Fin m} → (i ≡ j → k ≡ l) → (k ≡ l → i ≡ j) → Id n i j ≡ Id m k l
  Id-cong f g = cong (λ t → if t then 1# else 0#) (does-⇔ f g (_ ≟ _) (_ ≟ _))
    where open import Data.Bool.Base using ()

  ↑ˡ≢↑ʳ : ∀ {a b} (i : Fin a) (j : Fin b) → i ↑ˡ b ≡ a ↑ʳ j → ⊥
  ↑ˡ≢↑ʳ {a} {b} i j e = NP.<-irrefl refl (NP.<-≤-trans (NP.<-≤-trans (FP.toℕ<n i) (NP.m≤m+n a (toℕ j)))
    (NP.≤-reflexive (trans (sym (FP.toℕ-↑ʳ a j)) (trans (cong toℕ (sym e)) (FP.toℕ-↑ˡ i b)))))

Id-LL : ∀ {a b} (i j : Fin a) → Id (a + b) (i ↑ˡ b) (j ↑ˡ b) ≡ Id a i j
Id-LL {a} {b} i j = Id-cong (FP.↑ˡ-injective b i j) (cong (_↑ˡ b))

Id-RR : ∀ {a b} (i j : Fin b) → Id (a + b) (a ↑ʳ i) (a ↑ʳ j) ≡ Id b i j
Id-RR {a} {b} i j = Id-cong (FP.↑ʳ-injective a i j) (cong (a ↑ʳ_))

Id-LR : ∀ {a b} (i : Fin a) (j : Fin b) → Id (a + b) (i ↑ˡ b) (a ↑ʳ j) ≡ 0#
Id-LR {a} {b} i j with (i ↑ˡ b) ≟ (a ↑ʳ j)
... | yes e = ⊥-elim (↑ˡ≢↑ʳ i j e)
... | no _ = refl

Id-RL : ∀ {a b} (i : Fin b) (j : Fin a) → Id (a + b) (a ↑ʳ i) (j ↑ˡ b) ≡ 0#
Id-RL {a} {b} i j with (a ↑ʳ i) ≟ (j ↑ˡ b)
... | yes e = ⊥-elim (↑ˡ≢↑ʳ j i (sym e))
... | no _ = refl

-- Every index of Fin (a + b) is in the left or the right block.
block-cases : ∀ {a b} (P : Fin (a + b) → Set) → (∀ i → P (i ↑ˡ b)) → (∀ j → P (a ↑ʳ j)) → ∀ k → P k
block-cases {a} {b} P l r k = subst P (FP.join-splitAt a b k) (go (splitAt a k))
  where
  go : ∀ s → P (join a b s)
  go (inj₁ i) = l i
  go (inj₂ j) = r j

-- Rows U / W against columns A | B.
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.Elimination isField _≟_ inverse using (dot; dot-cong)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)

stack-L : ∀ {a b n} (U : Matrix a n) (W : Matrix b n) (x : Fin a) → stackM U W (x ↑ˡ b) ≡ U x
stack-L {a} {b} U W x = cong [ U , W ] (FP.splitAt-↑ˡ a x b)

stack-R : ∀ {a b n} (U : Matrix a n) (W : Matrix b n) (y : Fin b) → stackM U W (a ↑ʳ y) ≡ W y
stack-R {a} {b} U W y = cong [ U , W ] (FP.splitAt-↑ʳ a b y)

cat-L : ∀ {n a b} (A : Matrix n a) (B : Matrix n b) i (x : Fin a) → catC A B i (x ↑ˡ b) ≡ A i x
cat-L {a = a} {b} A B i x = cong [ A i , B i ] (FP.splitAt-↑ˡ a x b)

cat-R : ∀ {n a b} (A : Matrix n a) (B : Matrix n b) i (y : Fin b) → catC A B i (a ↑ʳ y) ≡ B i y
cat-R {a = a} {b} A B i y = cong [ A i , B i ] (FP.splitAt-↑ʳ a b y)

stack-cat-Id : ∀ {n a b} (U : Matrix a n) (W : Matrix b n) (A : Matrix n a) (B : Matrix n b) →
  U ∙ A ≈ Id a → (∀ i j → (U ∙ B) i j ≡ 0#) → (∀ i j → (W ∙ A) i j ≡ 0#) → W ∙ B ≈ Id b →
  ∀ k k′ → (stackM U W ∙ catC A B) k k′ ≡ Id (a + b) k k′
stack-cat-Id {n} {a} {b} U W A B UA UB WA WB = block-cases (λ k → ∀ k′ → (stackM U W ∙ catC A B) k k′ ≡ Id (a + b) k k′)
  (λ x → block-cases (λ k′ → (stackM U W ∙ catC A B) (x ↑ˡ b) k′ ≡ Id (a + b) (x ↑ˡ b) k′)
    (λ x′ → trans (trans (cong (λ r → dot r (λ i → catC A B i (x′ ↑ˡ b))) (stack-L U W x)) (dot-cong (U x) (λ i → cat-L A B i x′))) (trans (UA x x′) (sym (Id-LL {a} {b} x x′))))
    (λ y → trans (trans (cong (λ r → dot r (λ i → catC A B i (a ↑ʳ y))) (stack-L U W x)) (dot-cong (U x) (λ i → cat-R A B i y))) (trans (UB x y) (sym (Id-LR {a} {b} x y)))))
  (λ z → block-cases (λ k′ → (stackM U W ∙ catC A B) (a ↑ʳ z) k′ ≡ Id (a + b) (a ↑ʳ z) k′)
    (λ x′ → trans (trans (cong (λ r → dot r (λ i → catC A B i (x′ ↑ˡ b))) (stack-R U W z)) (dot-cong (W z) (λ i → cat-L A B i x′))) (trans (WA z x′) (sym (Id-RL {a} {b} z x′))))
    (λ y → trans (trans (cong (λ r → dot r (λ i → catC A B i (a ↑ʳ y))) (stack-R U W z)) (dot-cong (W z) (λ i → cat-R A B i y))) (trans (WB z y) (sym (Id-RR {a} {b} z y)))))
