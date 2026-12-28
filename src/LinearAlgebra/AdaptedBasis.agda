{-# OPTIONS --safe --without-K #-}
-- Adapted basis of a square-zero matrix (atg_11_2 §2 E).
--
-- For δ with δ·δ = 0 and rank r, `RowBasis.Factorization` gives δ = F·R with R·S = I_r, F = δ·S and G·F = I_r.
-- Then R·F = 0 (`RF0`), so the columns of F lie in ker R, and S, F, together with kernel generators of the left inverse
-- of [F | S], form a basis in which δ takes the canonical form [0 | I | 0] (`adapted`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.AdaptedBasis {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

import Data.Nat.Base as ℕ
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right; zero-left; zero-right)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (left-inverse; module Factorization)
open CommutativeRing Field using (0#)

module _ {n} (δ : Matrix n n) (dd : ∀ i j → (δ ∙ δ) i j ≡ 0#) where
  open Factorization δ using (r; R; S; F; G; right-inverse; factor; nullity-F)

  GF : G ∙ F ≈ Id r
  GF = proj₂ (left-inverse F nullity-F)

  private
    M = R ∙ F

    z1 : δ ∙ δ ≈ (F ∙ R) ∙ (F ∙ R)
    z1 = ≈-trans (∙-congˡ δ factor) (∙-congʳ (F ∙ R) factor)

    z2 : (F ∙ R) ∙ (F ∙ R) ≈ F ∙ (M ∙ R)
    z2 = ≈-trans (∙-assoc F R (F ∙ R)) (∙-congʳ F (≈-sym (∙-assoc R F R)))

    zFMR : ∀ i j → (F ∙ (M ∙ R)) i j ≡ 0#
    zFMR i j = trans (≈-sym z2 i j) (trans (≈-sym z1 i j) (dd i j))

    zMRS : ∀ i j → ((F ∙ (M ∙ R)) ∙ S) i j ≡ 0#
    zMRS = zero-left {A = F ∙ (M ∙ R)} S zFMR

    zG : ∀ i j → (G ∙ ((F ∙ (M ∙ R)) ∙ S)) i j ≡ 0#
    zG = zero-right G {B = (F ∙ (M ∙ R)) ∙ S} zMRS

    m1 : M ≈ (M ∙ R) ∙ S
    m1 = ≈-trans (≈-sym (Id-right M)) (≈-trans (∙-congʳ M (≈-sym right-inverse)) (≈-sym (∙-assoc M R S)))

    m2 : (M ∙ R) ∙ S ≈ (G ∙ F) ∙ ((M ∙ R) ∙ S)
    m2 = ≈-trans (≈-sym (Id-left ((M ∙ R) ∙ S))) (∙-congˡ ((M ∙ R) ∙ S) (≈-sym GF))

    m3 : (G ∙ F) ∙ ((M ∙ R) ∙ S) ≈ G ∙ ((F ∙ (M ∙ R)) ∙ S)
    m3 = ≈-trans (∙-assoc G F ((M ∙ R) ∙ S)) (∙-congʳ G (≈-sym (∙-assoc F (M ∙ R) S)))

  -- R·F = 0.
  RF0 : ∀ i j → (R ∙ F) i j ≡ 0#
  RF0 i j = trans (m1 i j) (trans (m2 i j) (trans (m3 i j) (zG i j)))

  open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-sub′; dot-congˡ)
  open import Matrix.Concat using (vcat)
  open import LinearAlgebra.BlockIdentity isField inverse nontrivial using (stack-cat-Id)
  open import Matrix.Concat using (hcat)
  open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-0#≈0#)
  open CommutativeRing Field using (_+_; -_; -‿inverseʳ; +-identityʳ)

  -- A left inverse of F that kills S: Lf1 = G − (G·S)·R.
  Lf1 : Matrix r n
  Lf1 a j = G a j + - ((G ∙ S) ∙ R) a j

  private
    GSR-F : ∀ a b → (((G ∙ S) ∙ R) ∙ F) a b ≡ 0#
    GSR-F a b = trans (∙-assoc (G ∙ S) R F a b) (zero-right (G ∙ S) {B = R ∙ F} RF0 a b)

    GSR-S : ∀ a b → (((G ∙ S) ∙ R) ∙ S) a b ≡ (G ∙ S) a b
    GSR-S a b = trans (∙-assoc (G ∙ S) R S a b) (trans (∙-congʳ (G ∙ S) right-inverse a b) (Id-right (G ∙ S) a b))

  Lf1F : Lf1 ∙ F ≈ Id r
  Lf1F a b = trans (dot-sub′ (λ j → G a j) (λ j → ((G ∙ S) ∙ R) a j) (λ j → F j b))
    (trans (cong₂ _+_ (GF a b) (trans (cong -_ (GSR-F a b)) -0#≈0#)) (+-identityʳ _))

  Lf1S : ∀ a b → (Lf1 ∙ S) a b ≡ 0#
  Lf1S a b = trans (dot-sub′ (λ j → G a j) (λ j → ((G ∙ S) ∙ R) a j) (λ j → S j b))
    (trans (cong (λ t → (G ∙ S) a b + - t) (GSR-S a b)) (-‿inverseʳ ((G ∙ S) a b)))

  -- [Lf1 ; R] is a left inverse of [F | S].
  F′ : Matrix n (r ℕ.+ r)
  F′ = hcat F S
  Lf′ : Matrix (r ℕ.+ r) n
  Lf′ = vcat Lf1 R

  Lf′F′ : Lf′ ∙ F′ ≈ Id (r ℕ.+ r)
  Lf′F′ = stack-cat-Id Lf1 R F S Lf1F Lf1S RF0 right-inverse

  import LinearAlgebra.BasisCompletion isField inverse nontrivial as BC

  private
    ν = Solve.nullity Lf′
    N = (r ℕ.+ r) ℕ.+ ν

  open import LinearAlgebra.BlockIdentity isField inverse nontrivial using (Id-LL; Id-RR; Id-LR; Id-RL; block-cases)
  open import Matrix.Concat using (hcat-left; hcat-right; vcat-bottom)
  open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-zeroʳ)
  import LinearAlgebra.KernelBasis isField inverse nontrivial as KB
  open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-col)

  -- The adapted basis g = [F | S | K] and its inverse.
  Gg : Matrix n N
  Gg = BC.g F′ Lf′ Lf′F′

  Gi : Matrix N n
  Gi = BC.ginv F′ Lf′ Lf′F′

  ι κ : Fin r → Fin N
  ι a = (a ↑ˡ r) ↑ˡ ν
  κ b = (r ↑ʳ b) ↑ˡ ν

  private
    Gg-ι : ∀ i a → Gg i (ι a) ≡ F i a
    Gg-ι i a = trans (hcat-left F′ (KB.K Lf′) i (a ↑ˡ r)) (hcat-left F S i a)

    Gg-κ : ∀ i b → Gg i (κ b) ≡ S i b
    Gg-κ i b = trans (hcat-left F′ (KB.K Lf′) i (r ↑ʳ b)) (hcat-right F S i b)

    Gg-K : ∀ i t → Gg i ((r ℕ.+ r) ↑ʳ t) ≡ KB.K Lf′ i t
    Gg-K i t = hcat-right F′ (KB.K Lf′) i t

    δF : ∀ i a → (δ ∙ F) i a ≡ 0#
    δF i a = trans (∙-congˡ F factor i a) (trans (∙-assoc F R F i a) (zero-right F {B = R ∙ F} RF0 i a))

    RK : ∀ b t → (R ∙ KB.K Lf′) b t ≡ 0#
    RK b t = trans (sym (dot-cong-row b t)) (KB.kernel-generators Lf′ (r ↑ʳ b) t)
      where
      dot-cong-row : ∀ b t → (Lf′ ∙ KB.K Lf′) (r ↑ʳ b) t ≡ (R ∙ KB.K Lf′) b t
      dot-cong-row b t = cong (λ row → dot row (λ i → KB.K Lf′ i t)) (vcat-bottom Lf1 R b)

    δK : ∀ i t → (δ ∙ KB.K Lf′) i t ≡ 0#
    δK i t = trans (∙-congˡ (KB.K Lf′) factor i t) (trans (∙-assoc F R (KB.K Lf′) i t) (zero-right F {B = R ∙ KB.K Lf′} RK i t))

    -- δ·g column by column: [0 | F | 0].
    δg-ι : ∀ i a → (δ ∙ Gg) i (ι a) ≡ 0#
    δg-ι i a = trans (dot-cong (δ i) (λ c → Gg-ι c a)) (δF i a)

    δg-κ : ∀ i b → (δ ∙ Gg) i (κ b) ≡ F i b
    δg-κ i b = trans (dot-cong (δ i) (λ c → Gg-κ c b)) refl

    δg-K : ∀ i t → (δ ∙ Gg) i ((r ℕ.+ r) ↑ʳ t) ≡ 0#
    δg-K i t = trans (dot-cong (δ i) (λ c → Gg-K c t)) (δK i t)

  -- The canonical form [0 | I | 0] = A′·B′ with unit-row matrices A′ k a = [k = ι a], B′ a j = [κ a = j].
  Xcan : Matrix N N
  Xcan = (λ k a → Id N k (ι a)) ∙ (λ a j → Id N (κ a) j)

  private
    Idκκ : ∀ c b → Id N (κ c) (κ b) ≡ Id r c b
    Idκκ c b = trans (Id-LL {r ℕ.+ r} {ν} (r ↑ʳ c) (r ↑ʳ b)) (Id-RR {r} {r} c b)

    Idκι : ∀ c a → Id N (κ c) (ι a) ≡ 0#
    Idκι c a = trans (Id-LL {r ℕ.+ r} {ν} (r ↑ʳ c) (a ↑ˡ r)) (Id-RL {r} {r} c a)

    IdκK : ∀ c t → Id N (κ c) ((r ℕ.+ r) ↑ʳ t) ≡ 0#
    IdκK c t = Id-LR {r ℕ.+ r} {ν} (r ↑ʳ c) t

    X-ι : ∀ k a → Xcan k (ι a) ≡ 0#
    X-ι k a = dot-zeroʳ (λ c → Id N k (ι c)) _ (λ c → Idκι c a)

    X-K : ∀ k t → Xcan k ((r ℕ.+ r) ↑ʳ t) ≡ 0#
    X-K k t = dot-zeroʳ (λ c → Id N k (ι c)) _ (λ c → IdκK c t)

    X-κ : ∀ k b → Xcan k (κ b) ≡ Id N k (ι b)
    X-κ k b = trans (dot-cong (λ c → Id N k (ι c)) (λ c → Idκκ c b)) (dot-col (λ c → Id N k (ι c)) b)

    Y-ι : ∀ k a → (Gi ∙ (δ ∙ Gg)) k (ι a) ≡ 0#
    Y-ι k a = dot-zeroʳ (Gi k) _ (λ i → δg-ι i a)

    Y-K : ∀ k t → (Gi ∙ (δ ∙ Gg)) k ((r ℕ.+ r) ↑ʳ t) ≡ 0#
    Y-K k t = dot-zeroʳ (Gi k) _ (λ i → δg-K i t)

    Y-κ : ∀ k b → (Gi ∙ (δ ∙ Gg)) k (κ b) ≡ Id N k (ι b)
    Y-κ k b = trans (dot-cong (Gi k) (λ i → trans (δg-κ i b) (sym (Gg-ι i b)))) (BC.ginv-g F′ Lf′ Lf′F′ k (ι b))

  -- g⁻¹·δ·g is the canonical form.
  Y≈Xcan : ∀ k j → (Gi ∙ (δ ∙ Gg)) k j ≡ Xcan k j
  Y≈Xcan k = block-cases (λ j → (Gi ∙ (δ ∙ Gg)) k j ≡ Xcan k j)
    (λ z → block-cases (λ z′ → (Gi ∙ (δ ∙ Gg)) k (z′ ↑ˡ ν) ≡ Xcan k (z′ ↑ˡ ν))
      (λ a → trans (Y-ι k a) (sym (X-ι k a)))
      (λ b → trans (Y-κ k b) (sym (X-κ k b))) z)
    (λ t → trans (Y-K k t) (sym (X-K k t)))

  -- rank [Lf1 ; R] = r + r, so n = (r + r) + ν.
  rank-Lf′ : Solve.rank Lf′ ≡ r ℕ.+ r
  rank-Lf′ = ≤-antisym (rank≤rows Lf′) (≤-trans (≤-reflexive (sym (rank-identity (r ℕ.+ r))))
    (≤-trans (≤-reflexive (rank-cong (≈-sym Lf′F′))) (Product.rank-productʳ Lf′ F′)))
    where open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive)
          open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
          open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-identity; rank-cong)

  dimension : n ≡ N
  dimension = trans (sym (Solve.rank-nullity Lf′)) (cong (ℕ._+ ν) rank-Lf′)

  g-ginv : Gg ∙ Gi ≈ Id n
  g-ginv = BC.g-ginv F′ Lf′ Lf′F′

  ginv-g : Gi ∙ Gg ≈ Id N
  ginv-g = BC.ginv-g F′ Lf′ Lf′F′

  private
    c1 : δ ≈ (δ ∙ Gg) ∙ Gi
    c1 = ≈-trans (≈-sym (Id-right δ)) (≈-trans (∙-congʳ δ (≈-sym g-ginv)) (≈-sym (∙-assoc δ Gg Gi)))

    c2 : (δ ∙ Gg) ∙ Gi ≈ Gg ∙ ((Gi ∙ (δ ∙ Gg)) ∙ Gi)
    c2 = ≈-trans (≈-sym (Id-left ((δ ∙ Gg) ∙ Gi))) (≈-trans (∙-congˡ ((δ ∙ Gg) ∙ Gi) (≈-sym g-ginv))
      (≈-trans (∙-assoc Gg Gi ((δ ∙ Gg) ∙ Gi)) (∙-congʳ Gg (≈-sym (∙-assoc Gi (δ ∙ Gg) Gi)))))

    Y≈ : Gi ∙ (δ ∙ Gg) ≈ Xcan
    Y≈ = Y≈Xcan

  -- Conjugacy to the canonical form: δ = g · Xcan · g⁻¹ with g·g⁻¹ = I_n, g⁻¹·g = I_N and N = (r + r) + ν = n.
  adapted : δ ≈ Gg ∙ (Xcan ∙ Gi)
  adapted = ≈-trans c1 (≈-trans c2 (∙-congʳ Gg (∙-congˡ Gi Y≈)))
