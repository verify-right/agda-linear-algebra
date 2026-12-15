{-# OPTIONS --safe --without-K #-}
-- Lower bound on the flattening rank across a cut from an identity subblock.
-- If S has indices u_k on the left side and v_l on the right side with
-- S(u_k, v_l) = δ_kl for k, l < r, then every factorization
-- S = Σ_{m<r′} L_m ⊗ R_m has r ≤ r′ (over a finite field).
-- Proof: X_{km} = L_m(u_k), Y_{ml} = R_m(v_l) satisfy X·Y = I_r;
-- apply `LinearAlgebra.InnerDimension.identity-factor-≤`.
-- Together with `Tensor.CutRank.factor-mono` this makes r a lower bound
-- for the flattening rank, preserved under cut restrictions.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutLowerBound {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_)
open import Level using (0ℓ)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.InnerDimension isField inverse nontrivial using (identity-factor-≤)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) hiding (Matrix; sum)
open import Tensor.Product (CommutativeRing.commutativeSemiring Fld) using () renaming (⊗ to ⊗ᵗ)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Fld)
open CommutativeRing Fld using (_*_; _+_)

cat : ∀ {ds es} → Index ds → Index es → Index (ds ++ es)
cat {[]}     tt        j = j
cat {d ∷ ds} (i , is)  j = i , cat is j

⊗-cat : ∀ {ds es} (L : Tensor ds) (Rt : Tensor es) (i : Index ds) (j : Index es) →
  ⊗ᵗ L Rt (cat i j) ≡ L i * Rt j
⊗-cat {[]}     L Rt tt       j = refl
⊗-cat {d ∷ ds} L Rt (i , is) j = ⊗-cat (tail-at L i) Rt is j

-- Identity subblock certificate and the lower bound.
lower-bound : ∀ {ds es r r′} (S : Tensor (ds ++ es))
  (u : Fin r → Index ds) (v : Fin r → Index es) →
  (∀ k l → S (cat (u k) (v l)) ≡ Id r k l) →
  Factor {ds} {es} r′ S → r ≤ r′
lower-bound {ds} {es} {r} {r′} S u v idb (factor L Rt e) =
  identity-factor-≤ X Y XY
  where
  X : Matrix r r′
  X k m = L m (u k)
  Y : Matrix r′ r
  Y m l = Rt m (v l)
  XY : ∀ k l → (X ∙ Y) k l ≡ Id r k l
  XY k l = trans
    (sum-cong-≋ {r′} (λ m → sym (⊗-cat (L m) (Rt m) (u k) (v l))))
    (trans (sym (e (cat (u k) (v l)))) (idb k l))
