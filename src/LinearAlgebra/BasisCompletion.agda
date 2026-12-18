{-# OPTIONS --safe --without-K #-}
-- Completing independent columns to a basis (atg_11_2 §2 E, first step).
--
-- Let F : n × L have a left inverse Lf : L × n (Lf·F = I_L), ν = nullity Lf, K : n × ν and Co : ν × n the kernel
-- generators and coordinates of Lf (`KernelBasis`). With the projection Proj = I − F·Lf onto ker Lf and
--   g = [F | K] : n × (L + ν),     g⁻¹ = [Lf ; Co·Proj] : (L + ν) × n,
-- we have g·g⁻¹ = I_n (`g-ginv`) and g⁻¹·g = I_{L+ν} (`ginv-g`). So the columns of F extend by kernel generators of Lf to a basis.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.BasisCompletion {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

import Data.Nat.Base as ℕ
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using ([_,_])
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; dot-add; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-col; dot-row; dot-sym)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right; zero-right)
import LinearAlgebra.KernelBasis isField inverse nontrivial as KB
open import LinearAlgebra.BlockIdentity isField inverse nontrivial using (catC; Id-LL; Id-RR; Id-LR; Id-RL; block-cases)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; +-identityʳ; +-identityˡ; -‿inverseʳ; zeroʳ)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)
open import Counting.WeightedFinite (CommutativeRing.+-commutativeMonoid Field) using (sum-↑)
import Algebra.Properties.Group as GP

private
  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

  dot-+ʳ : ∀ {n} (r x y : Row n) → dot r (λ a → x a + y a) ≡ dot r x + dot r y
  dot-+ʳ r x y = trans (dot-sym r _) (trans (dot-add x y r) (cong₂ _+_ (dot-sym x r) (dot-sym y r)))

  dot-zeroʳ : ∀ {n} (r x : Row n) → (∀ i → x i ≡ 0#) → dot r x ≡ 0#
  dot-zeroʳ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (r i *_) (z i)) (zeroʳ (r i)))) (sum-zero n)

  -- dot r (−y) = −dot r y.
  dot-neg : ∀ {n} (r y : Row n) → dot r (λ a → - y a) ≡ - dot r y
  dot-neg r y = trans (solve 2 (λ A B → B := (A :+ B) :+ :- A) refl (dot r y) (dot r (λ a → - y a)))
    (trans (cong (λ t → t + - dot r y) sums0) (+-identityˡ _))
    where
    sums0 : dot r y + dot r (λ a → - y a) ≡ 0#
    sums0 = trans (sym (dot-+ʳ r y (λ a → - y a))) (dot-zeroʳ r _ (λ a → -‿inverseʳ (y a)))

  dot-sub : ∀ {n} (r x y : Row n) → dot r (λ a → x a + - y a) ≡ dot r x + - dot r y
  dot-sub r x y = trans (dot-+ʳ r x (λ a → - y a)) (cong (dot r x +_) (dot-neg r y))

  -- Left version.
  dot-sub′ : ∀ {n} (x y z : Row n) → dot (λ a → x a + - y a) z ≡ dot x z + - dot y z
  dot-sub′ x y z = trans (dot-sym _ z) (trans (dot-sub z x y) (cong₂ _+_ (dot-sym z x) (cong -_ (dot-sym z y))))

module _ {n L} (F : Matrix n L) (Lf : Matrix L n) (LF : Lf ∙ F ≈ Id L) where
  private
    ν = Solve.nullity Lf
    K = KB.K Lf
    Co = KB.Coord Lf

  Proj : Matrix n n
  Proj i j = Id n i j + - (F ∙ Lf) i j

  P : Matrix ν n
  P = Co ∙ Proj

  g : Matrix n (L ℕ.+ ν)
  g = catC F K

  ginv : Matrix (L ℕ.+ ν) n
  ginv = stackM Lf P

  -- Lf·Proj = 0.
  Lf-Proj : ∀ a j → (Lf ∙ Proj) a j ≡ 0#
  Lf-Proj a j = trans (dot-sub (Lf a) (λ i → Id n i j) (λ i → (F ∙ Lf) i j))
    (trans (cong₂ (λ u v → u + - v) (dot-col (Lf a) j) (trans (sym (∙-assoc Lf F Lf a j)) (trans (∙-congˡ Lf LF a j) (Id-left Lf a j))))
      (-‿inverseʳ (Lf a j)))

  -- K·P = Proj: columns of Proj lie in ker Lf.
  KP : ∀ i j → (K ∙ P) i j ≡ Proj i j
  KP i j = KB.generators-span Lf (λ k → Proj k j) (λ a → Lf-Proj a j) i

  g-L : ∀ i a → g i (a ↑ˡ ν) ≡ F i a
  g-L i a = cong [ F i , K i ] (FP.splitAt-↑ˡ L a ν)

  g-R : ∀ i b → g i (L ↑ʳ b) ≡ K i b
  g-R i b = cong [ F i , K i ] (FP.splitAt-↑ʳ L ν b)

  ginv-L : ∀ a → ginv (a ↑ˡ ν) ≡ Lf a
  ginv-L a = cong [ Lf , P ] (FP.splitAt-↑ˡ L a ν)

  ginv-R : ∀ b → ginv (L ↑ʳ b) ≡ P b
  ginv-R b = cong [ Lf , P ] (FP.splitAt-↑ʳ L ν b)

  -- g·g⁻¹ = F·Lf + K·P.
  g-ginv-entry : ∀ i j → (g ∙ ginv) i j ≡ (F ∙ Lf) i j + (K ∙ P) i j
  g-ginv-entry i j = trans (sum-↑ L ν (λ k → g i k * ginv k j))
    (cong₂ _+_ (sum-cong-≋ {L} (λ a → cong₂ _*_ (g-L i a) (cong (λ r → r j) (ginv-L a))))
               (sum-cong-≋ {ν} (λ b → cong₂ _*_ (g-R i b) (cong (λ r → r j) (ginv-R b)))))

  -- g·g⁻¹ = I_n.
  g-ginv : ∀ i j → (g ∙ ginv) i j ≡ Id n i j
  g-ginv i j = trans (g-ginv-entry i j) (trans (cong (_+_ ((F ∙ Lf) i j)) (KP i j)) (cancel ((F ∙ Lf) i j) (Id n i j)))
    where
    cancel : ∀ x y → x + (y + - x) ≡ y
    cancel x y = solve 2 (λ x y → x :+ (y :+ :- x) := y) refl x y

  -- Proj·F = 0 and Proj·K = K.
  ProjF : ∀ i a → (Proj ∙ F) i a ≡ 0#
  ProjF i a = trans (dot-sub′ (λ k → Id n i k) (λ k → (F ∙ Lf) i k) (λ k → F k a))
    (trans (cong₂ (λ u v → u + - v) (dot-row i (λ k → F k a)) (trans (∙-assoc F Lf F i a) (trans (∙-congʳ F LF i a) (Id-right F i a))))
      (-‿inverseʳ (F i a)))

  ProjK : ∀ i b → (Proj ∙ K) i b ≡ K i b
  ProjK i b = trans (dot-sub′ (λ k → Id n i k) (λ k → (F ∙ Lf) i k) (λ k → K k b))
    (trans (cong₂ (λ u v → u + - v) (dot-row i (λ k → K k b)) FLfK) (trans (cong (λ t → K i b + t) neg0) (+-identityʳ (K i b))))
    where
    FLfK : dot ((F ∙ Lf) i) (λ k → K k b) ≡ 0#
    FLfK = trans (∙-assoc F Lf K i b) (zero-right F {B = Lf ∙ K} (KB.kernel-generators Lf) i b)
    neg0 : - 0# ≡ 0#
    neg0 = -0#≈0#
      where open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-0#≈0#)

  private
    ent : ∀ k k′ → (ginv ∙ g) k k′ ≡ dot (ginv k) (λ i → g i k′)
    ent k k′ = refl

    PF0 : ∀ b a → (P ∙ F) b a ≡ 0#
    PF0 b a = trans (∙-assoc Co Proj F b a) (zero-right Co {B = Proj ∙ F} ProjF b a)

    PK : ∀ b b′ → (P ∙ K) b b′ ≡ Id ν b b′
    PK b b′ = trans (∙-assoc Co Proj K b b′) (trans (∙-congʳ Co ProjK b b′) (KB.coordinates-of-generators Lf b b′))

    LL : ∀ a a′ → (ginv ∙ g) (a ↑ˡ ν) (a′ ↑ˡ ν) ≡ Id (L ℕ.+ ν) (a ↑ˡ ν) (a′ ↑ˡ ν)
    LL a a′ = trans (trans (cong (λ r → dot r (λ i → g i (a′ ↑ˡ ν))) (ginv-L a)) (dot-cong (Lf a) (λ i → g-L i a′)))
      (trans (LF a a′) (sym (Id-LL {L} {ν} a a′)))

    LR : ∀ a b → (ginv ∙ g) (a ↑ˡ ν) (L ↑ʳ b) ≡ Id (L ℕ.+ ν) (a ↑ˡ ν) (L ↑ʳ b)
    LR a b = trans (trans (cong (λ r → dot r (λ i → g i (L ↑ʳ b))) (ginv-L a)) (dot-cong (Lf a) (λ i → g-R i b)))
      (trans (KB.kernel-generators Lf a b) (sym (Id-LR {L} {ν} a b)))

    RL : ∀ b a → (ginv ∙ g) (L ↑ʳ b) (a ↑ˡ ν) ≡ Id (L ℕ.+ ν) (L ↑ʳ b) (a ↑ˡ ν)
    RL b a = trans (trans (cong (λ r → dot r (λ i → g i (a ↑ˡ ν))) (ginv-R b)) (dot-cong (P b) (λ i → g-L i a)))
      (trans (PF0 b a) (sym (Id-RL {L} {ν} b a)))

    RR : ∀ b b′ → (ginv ∙ g) (L ↑ʳ b) (L ↑ʳ b′) ≡ Id (L ℕ.+ ν) (L ↑ʳ b) (L ↑ʳ b′)
    RR b b′ = trans (trans (cong (λ r → dot r (λ i → g i (L ↑ʳ b′))) (ginv-R b)) (dot-cong (P b) (λ i → g-R i b′)))
      (trans (PK b b′) (sym (Id-RR {L} {ν} b b′)))

  -- g⁻¹·g = I_{L+ν}.
  ginv-g : ∀ k k′ → (ginv ∙ g) k k′ ≡ Id (L ℕ.+ ν) k k′
  ginv-g = block-cases (λ k → ∀ k′ → (ginv ∙ g) k k′ ≡ Id (L ℕ.+ ν) k k′)
    (λ a → block-cases (λ k′ → (ginv ∙ g) (a ↑ˡ ν) k′ ≡ Id (L ℕ.+ ν) (a ↑ˡ ν) k′) (LL a) (LR a))
    (λ b → block-cases (λ k′ → (ginv ∙ g) (L ↑ʳ b) k′ ≡ Id (L ℕ.+ ν) (L ↑ʳ b) k′) (RL b) (RR b))
