{-# OPTIONS --safe --without-K #-}
-- Finite-field counterparts of Li, Theorem 3.4 and Corollary 6.4.
-- https://arxiv.org/abs/1901.07158
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.BivariantRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_; _≤_)
open import Data.Nat.Properties using (+-assoc; +-comm; +-cancelˡ-≡; ≤-antisym; ≤-trans; ≤-reflexive)
open import Data.Fin.Base using (splitAt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; dot; dot-cong; module Solve)
open CommutativeRing Field using (semiring; 0#; +-identityʳ)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (∙-assoc; ∙-congˡ; ∙-congʳ; zero-right)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM; stack-kernel)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rel-kernel; rank-cong; rank-same-kernel)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor; factor-kernel)
open import Matrix.Base semiring using (·-identityʳ)
open import Freyd.Presentation semiring using
  (Obj; Map; idM; _∘_; _≈P_; ·-distribʳ-⊞; ∘-assoc; ∘-congʳ; ∘-congˡ; ∘-identityˡ; ∘-identityʳ; ≈P-trans; ≈P-sym)
open import Freyd.RingBridge Field using (module _≈¹_; ≈P⇒≈¹; kills; cokernel-lift-ring)
open import Freyd.Cokernel semiring using (coker; π; π∘f≈0; cokernel-factors; zeroMap)

open Obj using (ρ)
open Map using (datum; respects)

relativeRank : ∀ {g p n} → Matrix g n → Matrix p n → ℕ
relativeRank G P = Solve.rank (G ∙ K P)

rank-equation : ∀ {g p n} (G : Matrix g n) (P : Matrix p n) →
  Solve.rank (stackM G P) ≡ Solve.rank P + relativeRank G P
rank-equation = rel-kernel

generator-invariance : ∀ {g h p n} (G : Matrix g n) (H : Matrix h n) (P : Matrix p n) →
  Factors G H → Factors H G → relativeRank G P ≡ relativeRank H P
generator-invariance G H P gh hg = +-cancelˡ-≡ (Solve.rank P) _ _
  (trans (sym (rel-kernel G P)) (trans (rank-same-kernel (stackM G P) (stackM H P)
    (λ x k → let v = Equivalence.to (stack-kernel G P x) k
             in Equivalence.from (stack-kernel H P x) (factor-kernel G H hg x (proj₁ v) , proj₂ v))
    (λ x k → let v = Equivalence.to (stack-kernel H P x) k
             in Equivalence.from (stack-kernel G P x) (factor-kernel H G gh x (proj₁ v) , proj₂ v)))
    (rel-kernel H P)))

-- Add G to P, then H to the enlarged relation space.
quotient-chain : ∀ {g h p n} (G : Matrix g n) (H : Matrix h n) (P : Matrix p n) →
  relativeRank (stackM H G) P ≡ relativeRank G P + relativeRank H (stackM G P)
quotient-chain G H P = +-cancelˡ-≡ (Solve.rank P) _ _
  (trans (sym (rel-kernel (stackM H G) P))
    (trans reassociate
      (trans (rel-kernel H (stackM G P))
        (trans (cong (_+ relativeRank H (stackM G P)) (rel-kernel G P))
          (+-assoc (Solve.rank P) (relativeRank G P) (relativeRank H (stackM G P)))))))
  where
  reassociate : Solve.rank (stackM (stackM H G) P) ≡ Solve.rank (stackM H (stackM G P))
  reassociate = rank-same-kernel _ _ to from
    where
    to : ∀ x → Kernel (stackM (stackM H G) P) x → Kernel (stackM H (stackM G P)) x
    to x k =
      let hg , kp = Equivalence.to (stack-kernel (stackM H G) P x) k
          kh , kg = Equivalence.to (stack-kernel H G x) hg
      in Equivalence.from (stack-kernel H (stackM G P) x)
        (kh , Equivalence.from (stack-kernel G P x) (kg , kp))
    from : ∀ x → Kernel (stackM H (stackM G P)) x → Kernel (stackM (stackM H G) P) x
    from x k =
      let kh , gp = Equivalence.to (stack-kernel H (stackM G P) x) k
          kg , kp = Equivalence.to (stack-kernel G P x) gp
      in Equivalence.from (stack-kernel (stackM H G) P x)
        (Equivalence.from (stack-kernel H G x) (kh , kg) , kp)

mapRank : ∀ {X Y} → Map X Y → ℕ
mapRank {Y = Y} f = relativeRank (datum f) (ρ Y)

mapRank-cong : ∀ {X Y} {f g : Map X Y} → f ≈P g → mapRank f ≡ mapRank g
mapRank-cong {Y = Y} {f} {g} equal = rank-cong {X = datum f ∙ N} {Y = datum g ∙ N}
  λ i j → trans (∙-congˡ N (_≈¹_.eq one-sided) i j)
    (trans (·-distribʳ-⊞ (datum g) (_≈¹_.H one-sided ∙ ρ Y) N i j)
      (trans (CommutativeRing.+-cong Field refl (vanishes i j)) (+-identityʳ _)))
  where
  N = K (ρ Y)
  one-sided = ≈P⇒≈¹ equal
  W = _≈¹_.H one-sided
  vanishes : ∀ i j → ((W ∙ ρ Y) ∙ N) i j ≡ 0#
  vanishes i j = trans (∙-assoc W (ρ Y) N i j)
    (zero-right W (kernel-generators (ρ Y)) i j)

-- A respecting map sends relations to relations. Dually its action on
-- columns sends the target relation kernel into the source relation kernel.
postcompose-rank : ∀ {X Y Z} (f : Map X Y) (g : Map Y Z) → mapRank (g ∘ f) ≤ mapRank f
postcompose-rank {Y = Y} {Z} f g =
  ≤-trans (≤-reflexive equal-rank)
    (Product.rank-productʳ (datum f ∙ K (ρ Y)) coordinates)
  where
  N = K (ρ Z)
  Q = datum g ∙ N
  coordinates = Coord (ρ Y) ∙ Q
  annihilates : ∀ i j → (ρ Y ∙ Q) i j ≡ 0#
  annihilates i j = trans (sym (∙-assoc (ρ Y) (datum g) N i j))
    (trans (∙-congˡ N (respects g) i j)
      (trans (∙-assoc (Map.witness g) (ρ Z) N i j)
        (zero-right (Map.witness g) (kernel-generators (ρ Z)) i j)))
  reconstructed : ∀ i j → (K (ρ Y) ∙ coordinates) i j ≡ Q i j
  reconstructed i j = generators-span (ρ Y) (λ l → Q l j) (λ l → annihilates l j) i
  equal-rank : mapRank (g ∘ f) ≡ Solve.rank ((datum f ∙ K (ρ Y)) ∙ coordinates)
  equal-rank = rank-cong {X = (datum f ∙ datum g) ∙ N} {Y = (datum f ∙ K (ρ Y)) ∙ coordinates}
    (λ i j → trans (∙-assoc (datum f) (datum g) N i j)
      (trans (∙-congʳ (datum f) (λ l t → sym (reconstructed l t)) i j)
        (sym (∙-assoc (datum f) (K (ρ Y)) coordinates i j))))

target-iso-invariance : ∀ {X Y Z} (f : Map X Y) (u : Map Y Z) (v : Map Z Y) →
  (v ∘ u) ≈P idM Y → mapRank (u ∘ f) ≡ mapRank f
target-iso-invariance f u v inv = ≤-antisym (postcompose-rank f u)
  (≤-trans (≤-reflexive (sym (mapRank-cong
    (≈P-trans (≈P-sym (∘-assoc f u v)) (≈P-trans (∘-congˡ f inv) (∘-identityˡ f))))))
    (postcompose-rank (u ∘ f) v))

precompose-rank : ∀ {X Y Z} (f : Map X Y) (g : Map Y Z) → mapRank (g ∘ f) ≤ mapRank g
precompose-rank {Z = Z} f g =
  ≤-trans (≤-reflexive (rank-cong {X = (datum f ∙ datum g) ∙ K (ρ Z)}
                                  {Y = datum f ∙ (datum g ∙ K (ρ Z))}
                                  (∙-assoc (datum f) (datum g) (K (ρ Z)))))
    (rank-product (datum f) (datum g ∙ K (ρ Z)))

source-iso-invariance : ∀ {X Y Z} (g : Map Y Z) (u : Map X Y) (v : Map Y X) →
  (u ∘ v) ≈P idM Y → mapRank (g ∘ u) ≡ mapRank g
source-iso-invariance g u v inv = ≤-antisym (precompose-rank u g)
  (≤-trans (≤-reflexive (sym (mapRank-cong
    (≈P-trans (∘-assoc v u g) (≈P-trans (∘-congʳ g inv) (∘-identityʳ g))))))
    (precompose-rank v (g ∘ u)))

relation-invariance : ∀ {g p s n} (G : Matrix g n) (P : Matrix p n) (Q : Matrix s n) →
  (∀ x → Kernel P x → Kernel Q x) → (∀ x → Kernel Q x → Kernel P x) →
  relativeRank G P ≡ relativeRank G Q
relation-invariance G P Q in-Q in-P = +-cancelˡ-≡ (Solve.rank P) _ _
  (trans (sym (rel-kernel G P))
    (trans (rank-same-kernel (stackM G P) (stackM G Q)
      (λ x k → let v = Equivalence.to (stack-kernel G P x) k
               in Equivalence.from (stack-kernel G Q x) (proj₁ v , in-Q x (proj₂ v)))
      (λ x k → let v = Equivalence.to (stack-kernel G Q x) k
               in Equivalence.from (stack-kernel G P x) (proj₁ v , in-P x (proj₂ v))))
      (trans (rel-kernel G Q) (cong (_+ relativeRank G Q) (sym (rank-same-kernel P Q in-Q in-P))))))

module _ {X Y Z : Obj} (f : Map X Y) (g : Map Y Z) where
  private
    kills-composite : ((π (g ∘ f) ∘ g) ∘ f) ≈P zeroMap X (coker (g ∘ f))
    kills-composite = ≈P-trans (∘-assoc f g (π (g ∘ f))) (π∘f≈0 (g ∘ f))

  induced : Map (coker f) (coker (g ∘ f))
  induced = cokernel-lift-ring f (π (g ∘ f) ∘ g)
    kills-composite

  induced-commutes : (induced ∘ π f) ≈P (π (g ∘ f) ∘ g)
  induced-commutes = cokernel-factors f (π (g ∘ f) ∘ g)
    (kills f (π (g ∘ f) ∘ g) kills-composite)

  private
    G = datum g
    H = datum (g ∘ f)
    P = ρ Z
    S = ρ (coker (g ∘ f))

    first : Factors (stackM G H) G
    first = factor G (stackM G H) λ x k →
      Equivalence.from (stack-kernel G H x)
        (k , factor-kernel G H (datum f , λ _ _ → refl) x k)

    second : Factors G (stackM G H)
    second = factor (stackM G H) G λ x k → proj₁ (Equivalence.to (stack-kernel G H x) k)

    row-eq : ∀ i j → S i j ≡ stackM P H i j
    row-eq i j with splitAt (Obj.rel Z) i
    ... | inj₁ _ = refl
    ... | inj₂ _ = refl

    to-sum : ∀ x → Kernel S x → Kernel (stackM H P) x
    to-sum x k =
      let v = Equivalence.to (stack-kernel P H x) (λ i → trans (sym (dot-row x i)) (k i))
      in Equivalence.from (stack-kernel H P x) (proj₂ v , proj₁ v)
      where
      dot-row : ∀ x i → dot (S i) x ≡ dot (stackM P H i) x
      dot-row x i = trans (dot-sym (S i) x) (trans (dot-cong x (row-eq i)) (dot-sym x (stackM P H i)))

    from-sum : ∀ x → Kernel (stackM H P) x → Kernel S x
    from-sum x k i = trans (dot-sym (S i) x)
      (trans (dot-cong x (row-eq i)) (trans (dot-sym x (stackM P H i)) (p i)))
      where
      v = Equivalence.to (stack-kernel H P x) k
      p = Equivalence.from (stack-kernel P H x) (proj₂ v , proj₁ v)

    induced-rank : mapRank induced ≡ relativeRank G (stackM H P)
    induced-rank = trans
      (rank-cong {X = datum induced ∙ K S} {Y = G ∙ K S}
        (∙-congˡ (K S) (·-identityʳ G)))
      (relation-invariance G S (stackM H P) to-sum from-sum)

  composition-rank : mapRank g ≡ mapRank (g ∘ f) + mapRank induced
  composition-rank = trans (sym (generator-invariance (stackM G H) G P first second))
    (trans (quotient-chain H G P) (cong (mapRank (g ∘ f) +_) (sym induced-rank)))
