{-# OPTIONS --safe --without-K #-}
-- Length form of the snake lemma for a composite of two rectangular matrices, the first with torsion cokernel.
--
-- In the row convention F : a × b and G : b × n are the maps f : Rᵃ → Rᵇ, g : Rᵇ → Rⁿ, and g ∘ f is F·G. The snake
-- lemma gives the exact sequence
--   0 → ker f → ker (g∘f) → ker g → coker f → coker (g∘f) → coker g → 0.
-- Let X = ker g/(ker g ∩ im f) be the image of the connecting map, and ℓ the length of the π-primary torsion.
-- If coker f is torsion, that is, rank F = b, then for every G
--   ℓ(coker (g∘f)) + ℓ(X) = ℓ(coker f) + ℓ(coker g)          (`length-snake`).
-- X is presented by `Freyd.RelativeImage.Relative wk F K`, where the rows of K span ker g. For square F and G of
-- full rank, X = 0 and this is `Algebra.LengthSnakeSquare.length-snake-square`.
--
-- The hypothesis on f is needed. For f = (p , 1) : ℤ → ℤ² and g the first projection, coker f ≅ ℤ, coker g = 0 and
-- coker (g∘f) = ℤ/p, so ℓ(coker f) + ℓ(coker g) = 0 and ℓ(coker (g∘f)) = 1.
--
-- Proof. Two uses of `Algebra.TorsionLengthAdditivity.additive`, with Y = im g/im (g∘f) = Rᵇ/(im f + ker g):
--   0 → X → coker f → Y → 0            ℓ(coker f) = ℓ(X) + ℓ(Y),
--   0 → Y → coker (g∘f) → coker g → 0   ℓ(coker (g∘f)) = ℓ(Y) + ℓ(coker g).
-- X and Y are torsion because coker f is.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §9, Lemma 9.1.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Freyd.Kernel
module Algebra.LengthSnakeGeneral {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (wk : Freyd.Kernel.WeakKernel R)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (vcat; vcat-·)
open import Matrix.RowSpanOrder R
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ·-distribʳ-⊞)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.RelativeImage R using (Through; module Relative)
open Freyd.Kernel.WeakKernel wk using (ker; ker-zero; ker-fact)
import Algebra.EuclideanSmith R E M as S
open S using (Result)
open import Algebra.TorsionLength R E M
open import Algebra.TorsionLengthAdditivity R E M using (additive)
open import Algebra.UniformizerValuation R using (Uniformizer)

private variable a b n : ℕ

-- The relations of X = ker g/(ker g ∩ im f), on the generators of ker g.
connecting : (F : Matrix a b) (G : Matrix b n) → Matrix (Relative.generators wk F (proj₂ (ker G))) (proj₁ (ker G))
connecting F G = Relative.preimage wk F (proj₂ (ker G))

module _ (U : Uniformizer) {F : Matrix a b} {G : Matrix b n}
  (rF : Result F) (rG : Result G) (rFG : Result (F · G)) (rX : Result (connecting F G))
  (torsion : rank rF P.≡ b)
  where

  private
    K = proj₂ (ker G)
    module X = Relative wk F K
    rY = S.smith (vcat F K)
    rGG = S.smith (vcat (F · G) G)

    killed = full-rank-torsion U rF torsion
    d = proj₁ killed
    d≢0 = proj₁ (proj₂ killed)
    F-kills : Through F (scalar d)
    F-kills = proj₂ (proj₂ killed)

  -- X is torsion.
  connecting-torsion : rank rX P.≡ proj₁ (ker G)
  connecting-torsion = torsion-full-rank U rX d≢0 (X.lift (scalar d)
    (through-cong {A = F} {K · scalar d} {scalar d · K} (≋-sym (scalar-central d K))
      (through-left {A = F} {scalar d} K F-kills)))

  private
    Y-torsion : rank rY P.≡ b
    Y-torsion = torsion-full-rank U rY d≢0
      (through-trans {A = vcat F K} {F} {scalar d} (through-top {A = vcat F K} {F} {K} through-refl) F-kills)

    first : torsion-length U rF P.≡ torsion-length U rX ℕ.+ torsion-length U rY
    first = additive U {B = F} {K} {connecting F G} rF rX rY connecting-torsion
      (X.realize (connecting F G) through-refl) X.lift

    -- V·G = T·F·G gives V = T·F + L·K.
    complete : ∀ {q} (V : Matrix q b) → Through (F · G) (V · G) → Through (vcat F K) V
    complete V (T , e) = through-cong {A = vcat F K} {(V ⊞ negM (T · F)) ⊞ (T · F)} {V} restore
      (through-⊞ {A = vcat F K} {V ⊞ negM (T · F)} {T · F}
        (through-trans {A = vcat F K} {K} {V ⊞ negM (T · F)} (through-bottom {A = vcat F K} {F} {K} through-refl)
          (ker-fact G (V ⊞ negM (T · F)) in-kernel))
        (through-trans {A = vcat F K} {F} {T · F} (through-top {A = vcat F K} {F} {K} through-refl) (T , ≋-refl)))
      where
      in-kernel : (V ⊞ negM (T · F)) · G ≋ (λ _ _ → 0#)
      in-kernel = ≋-trans (·-distribʳ-⊞ V (negM (T · F)) G) (≋-trans (⊞-cong {B = negM (T · F) · G} (≋-sym e)
        (≋-trans (negM-· (T · F) G) (λ i j → -‿cong (·-assoc T F G i j)))) (⊞-neg (T · (F · G))))
      restore : (V ⊞ negM (T · F)) ⊞ (T · F) ≋ V
      restore i j = trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _))

    sound : Through (F · G) (vcat F K · G)
    sound = through-cong {A = F · G} {vcat (F · G) (K · G)} {vcat F K · G} (≋-sym (vcat-· F K G))
      (through-vcat {A = F · G} {F · G} {K · G} through-refl
        ((λ _ _ → 0#) , ≋-trans (zero-· (F · G)) (≋-sym (ker-zero G))))

    second : torsion-length U rFG P.≡ torsion-length U rY ℕ.+ torsion-length U rG
    second = P.trans (additive U {B = F · G} {G} {vcat F K} rFG rY rGG Y-torsion sound complete)
      (P.cong (torsion-length U rY ℕ.+_) (same-span-length U rGG rG
        (through-bottom {A = vcat (F · G) G} {F · G} {G} through-refl)
        (through-vcat {A = G} {F · G} {G} (F , ≋-refl) through-refl)))

  -- ℓ(coker (g∘f)) + ℓ(X) = ℓ(coker f) + ℓ(coker g).
  length-snake : torsion-length U rFG ℕ.+ torsion-length U rX P.≡ torsion-length U rF ℕ.+ torsion-length U rG
  length-snake = P.trans (P.cong (ℕ._+ torsion-length U rX) second)
    (P.trans (shuffle (torsion-length U rY) (torsion-length U rG) (torsion-length U rX))
      (P.cong (ℕ._+ torsion-length U rG) (P.sym first)))
    where
    import Data.Nat.Properties as NP
    shuffle : ∀ y g x → (y ℕ.+ g) ℕ.+ x P.≡ (x ℕ.+ y) ℕ.+ g
    shuffle y g x = P.trans (NP.+-comm (y ℕ.+ g) x) (P.sym (NP.+-assoc x y g))
