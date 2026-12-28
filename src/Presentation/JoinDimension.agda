{-# OPTIONS --safe --without-K #-}
-- The kernel of the column concatenation J = [K_R | K_S] has the dimension of ker R ∩ ker S.
--
-- With T = [R; S], K_T its kernel generators and Coord its coordinates, put
--   E = [Coord_R K_T ; −Coord_S K_T]   ((νR+νS) × ν_T),   D = [Coord_T K_R | 0]   (ν_T × (νR+νS)).
-- Then J E = K_R Coord_R K_T − K_S Coord_S K_T = K_T − K_T = 0, D E = Coord_T K_T = I, and every
-- (a, b) with K_R a + K_S b = 0 equals E D (a, b): x = K_R a = −K_S b lies in ker T, a = Coord_R x,
-- b = −Coord_S x. By `LinearAlgebra.KernelDimension.kernel-nullity`,
--     nullity J = nullity [R; S].                                   (`nullity-cat`)
-- Together with rank–nullity for J this is the modular law of the subspace lattice (see
-- `Presentation.Subspace`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.JoinDimension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Fin.Base as Fin using (splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using (_⊎_; [_,_])
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; module Solve; Kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-sym)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-neg)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; coordinates-of-generators; generators-span)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (kernel-nullity)
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack-kernel; stack-top; stack-bottom)
open import Matrix.Concat using (vcat; hcat)
open import Presentation.Join isField inverse nontrivial using (dot-cat; dot-add-vec; gen-kernel; joinC)
import Presentation.Image isField inverse nontrivial as Image
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum; sum-cong-≋)
open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-‿involutive; -0#≈0#)
open CommutativeRing Field using (_*_; -_; 0#; +-identityˡ; +-identityʳ; -‿inverseʳ) renaming (_+_ to _⊞_)

module _ {m s n : ℕ} (R : Matrix m n) (S : Matrix s n) where
  private
    T = vcat R S
    νR = Solve.nullity R
    νS = Solve.nullity S
    ν  = Solve.nullity T
    KR = K R
    KS = K S
    KT = K T
    CT = Coord T
    J : Matrix n (νR ℕ.+ νS)
    J = hcat KR KS

    -- columns of K_T lie in ker R and ker S
    xk : Fin ν → Row n
    xk k l = KT l k
    kerR : ∀ k → Kernel R (xk k)
    kerR k = stack-top R S (xk k) (λ i → kernel-generators T i k)
    kerS : ∀ k → Kernel S (xk k)
    kerS k = stack-bottom R S (xk k) (λ i → kernel-generators T i k)

  -- rows equal pointwise have equal dot products
  dot-congˡ : ∀ {n} {r r′ : Row n} (x : Row n) → (∀ j → r j ≡ r′ j) → dot r x ≡ dot r′ x
  dot-congˡ {n} x e = sum-cong-≋ {n} (λ j → cong (_* x j) (e j))

  dot-negˡ : ∀ {n} (r x : Row n) → dot (λ j → - r j) x ≡ - dot r x
  dot-negˡ r x = trans (dot-sym (λ j → - r j) x) (trans (dot-neg x r) (cong -_ (dot-sym x r)))

  EA : Matrix νR ν
  EA = Coord R ∙ KT
  EB : Matrix νS ν
  EB j k = - (Coord S ∙ KT) j k
  E : Matrix (νR ℕ.+ νS) ν
  E = vcat EA EB
  Z : Matrix ν νS
  Z _ _ = 0#
  D : Matrix ν (νR ℕ.+ νS)
  D = hcat (CT ∙ KR) Z

  evalE : Fin νR ⊎ Fin νS → Row ν
  evalE = [ EA , EB ]

  E↑ˡ : ∀ j k → E (j ↑ˡ νS) k ≡ EA j k
  E↑ˡ j k = cong (λ t → evalE t k) (splitAt-↑ˡ νR j νS)
  E↑ʳ : ∀ j k → E (νR ↑ʳ j) k ≡ EB j k
  E↑ʳ j k = cong (λ t → evalE t k) (splitAt-↑ʳ νR νS j)

  HE : ∀ i k → (J ∙ E) i k ≡ 0#
  HE i k = trans (dot-cat KR KS i (λ j → E j k))
    (trans (cong₂ _⊞_ first second) (-‿inverseʳ (KT i k)))
    where
    x = xk k
    first : dot (KR i) (λ j → E (j ↑ˡ νS) k) ≡ KT i k
    first = trans (dot-cong (KR i) (λ j → E↑ˡ j k)) (generators-span R x (kerR k) i)
    second : dot (KS i) (λ j → E (νR ↑ʳ j) k) ≡ - KT i k
    second = trans (dot-cong (KS i) (λ j → E↑ʳ j k))
               (trans (dot-neg (KS i) (λ j → dot (Coord S j) x)) (cong -_ (generators-span S x (kerS k) i)))

  DE : ∀ i k → (D ∙ E) i k ≡ Id ν i k
  DE i k = trans (dot-cat (CT ∙ KR) Z i (λ j → E j k)) (trans (cong₂ _⊞_ first (Image.dot-zeroRow (Z i) _ (λ _ → refl))) (+-identityʳ _))
    where
    x = xk k
    v : Row νR
    v j = EA j k
    v≡ : ∀ j → dot (KR j) v ≡ x j
    v≡ = generators-span R x (kerR k)
    first : dot ((CT ∙ KR) i) (λ j → E (j ↑ˡ νS) k) ≡ Id ν i k
    first = trans (dot-cong ((CT ∙ KR) i) (λ j → E↑ˡ j k))
              (trans (Product.assoc CT KR i v)
                (trans (dot-cong (CT i) v≡) (coordinates-of-generators T i k)))

  span : ∀ x → Kernel J x → ∀ j → dot (E j) (λ i → dot (D i) x) ≡ x j
  span x kJ j = go (splitAt νR j) (join-splitAt νR νS j)
    where
    open import Data.Fin.Properties using (join-splitAt)
    open import Data.Fin.Base using (join)
    open import Data.Sum.Base using (inj₁; inj₂)
    open CommutativeRing Field using (+-assoc)
    a : Row νR
    a l = x (l ↑ˡ νS)
    b : Row νS
    b l = x (νR ↑ʳ l)
    u : Row n
    u l = dot (KR l) a
    w : Row n
    w l = dot (KS l) b
    -- J x = 0 means u + w = 0, so u = − w
    uw : ∀ i → u i ⊞ w i ≡ 0#
    uw i = trans (sym (dot-cat KR KS i x)) (kJ i)
    u≡ : ∀ i → u i ≡ - w i
    u≡ i = trans (sym (+-identityʳ (u i)))
             (trans (cong (u i ⊞_) (sym (-‿inverseʳ (w i))))
               (trans (sym (+-assoc (u i) (w i) (- w i)))
                 (trans (cong (_⊞ - w i) (uw i)) (+-identityˡ (- w i)))))
    kuR : Kernel R u
    kuR = gen-kernel R a
    kuS : Kernel S u
    kuS i = trans (dot-cong (S i) u≡) (trans (dot-neg (S i) w) (trans (cong -_ (gen-kernel S b i)) -0#≈0#))
    ku : Kernel T u
    ku = stack-kernel R S u kuR kuS
    vec : Row ν
    vec i = dot (D i) x
    vec≡ : ∀ i → vec i ≡ dot (CT i) u
    vec≡ i = trans (dot-cat (CT ∙ KR) Z i x)
               (trans (cong₂ _⊞_ (Product.assoc CT KR i a) (Image.dot-zeroRow (Z i) b (λ _ → refl))) (+-identityʳ _))
    KTvec : ∀ l → dot (KT l) vec ≡ u l
    KTvec l = trans (dot-cong (KT l) vec≡) (generators-span T u ku l)
    -- row j of Coord ∙ KT applied to vec
    through : ∀ {c} (C : Matrix c n) (j′ : Fin c) → dot ((C ∙ KT) j′) vec ≡ dot (C j′) u
    through C j′ = trans (Product.assoc C KT j′ vec) (dot-cong (C j′) KTvec)
    back : ∀ {ν′} (Kn : Matrix n ν′) (Cd : Matrix ν′ n) → (∀ i j → (Cd ∙ Kn) i j ≡ Id ν′ i j) →
           ∀ (y : Row ν′) j′ → dot (Cd j′) (λ l → dot (Kn l) y) ≡ y j′
    back Kn Cd id y j′ = trans (sym (Product.assoc Cd Kn j′ y)) (trans (dot-congˡ y (id j′)) (dot-row j′ y))
    Qˡ : ∀ j′ → dot (E (j′ ↑ˡ νS)) vec ≡ x (j′ ↑ˡ νS)
    Qˡ j′ = trans (dot-congˡ vec (E↑ˡ j′)) (trans (through (Coord R) j′) (back KR (Coord R) (coordinates-of-generators R) a j′))
    Qʳ : ∀ j′ → dot (E (νR ↑ʳ j′)) vec ≡ x (νR ↑ʳ j′)
    Qʳ j′ = trans (dot-congˡ vec (E↑ʳ j′))
              (trans (dot-negˡ ((Coord S ∙ KT) j′) vec)
                (trans (cong -_ (through (Coord S) j′))
                  (trans (cong -_ (trans (dot-cong (Coord S j′) u≡) (dot-neg (Coord S j′) w)))
                    (trans (-‿involutive _) (back KS (Coord S) (coordinates-of-generators S) b j′)))))
    go : ∀ t → join νR νS t ≡ j → dot (E j) vec ≡ x j
    go (inj₁ j′) e = trans (cong (λ z → dot (E z) vec) (sym e)) (trans (Qˡ j′) (cong x e))
    go (inj₂ j′) e = trans (cong (λ z → dot (E z) vec) (sym e)) (trans (Qʳ j′) (cong x e))

  nullity-cat : Solve.nullity J ≡ Solve.nullity T
  nullity-cat = kernel-nullity J E D HE DE span

  -- Dimension modularity: dim (A + B) + dim (A ∩ B) = dim A + dim B.
  modular-nullity : Solve.nullity (joinC R S) ℕ.+ Solve.nullity T ≡ νR ℕ.+ νS
  modular-nullity = trans (cong₂ ℕ._+_ (Image.nullity-annihilator J) (sym nullity-cat)) (Solve.rank-nullity J)
