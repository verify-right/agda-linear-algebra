{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ConditionalGluing {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero)
open import Data.Fin.Base as Fin using (_↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse
  using (Matrix; Row; Field; Kernel; dot; dot-cong; dot-add; module Solve)
open CommutativeRing Field using (_+_; _*_; -_; 0#; zeroʳ; -‿inverseʳ; +-identityʳ; +-identityˡ; +-group)
open import Algebra.Properties.Group +-group using (∙-cancelʳ)
open import LinearAlgebra.Factorization isField _≟_ inverse using
  (Factors; factor; factor-kernel; comb; InRowSpan; row-factor; kernel-mono; Determines; factors⇒determines; determines⇒kernel)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; dot-sym)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.ConditionalMutualInformation isField inverse nontrivial
  using (information; conditionedIntersection; zero-information⇔contained)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import LinearAlgebra.SolutionCount isField inverse nontrivial using (dot-sub)
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Freyd.RowIntersection Field using (module Pullback)
open import Freyd.Cokernel (CommutativeRing.semiring Field) using (sum-split)

private
  infix 4 _observes_≈_
  _observes_≈_ : ∀ {m n} → Matrix m n → Row n → Row n → Set
  M observes x ≈ y = ∀ i → dot (M i) x ≡ dot (M i) y

  dot-add-right : ∀ {n} (r x y : Row n) →
    dot r (λ i → x i + y i) ≡ dot r x + dot r y
  dot-add-right r x y = trans (dot-sym r _) (trans (dot-add x y r)
    (cong₂ _+_ (dot-sym x r) (dot-sym y r)))

  dot-zeros : ∀ {n} (r x : Row n) → (∀ i → x i ≡ 0#) → dot r x ≡ 0#
  dot-zeros {n} r x e = trans (sum-cong-≋ {n} (λ i → trans (cong (r i *_) (e i)) (zeroʳ (r i)))) (zeros n)

  swap-cancel : ∀ s t → (s + t) + - s ≡ t
  swap-cancel s t = trans (cong (_+ - s) (CommutativeRing.+-comm Field s t))
    (trans (CommutativeRing.+-assoc Field t s (- s))
      (trans (cong (t +_) (-‿inverseʳ s)) (+-identityʳ t)))

  belongs : ∀ {m n} (M : Matrix m n) (r : Row n) →
    Kernel (K M ᵀ) r → InRowSpan M r
  belongs M r k = row-factor M r λ x kx →
    trans (dot-sym r x)
      (kernel-mono (K M ᵀ) (λ i → dot (Coord M i) x) x
        (λ j → trans (sym (generators-span M x kx j))
          (dot-sym (K M j) (λ i → dot (Coord M i) x))) r k)

  stack-observes : ∀ {m p n} (M : Matrix m n) (N : Matrix p n) (x y : Row n) →
    M observes x ≈ y → N observes x ≈ y → vcat M N observes x ≈ y
  stack-observes {m} M N x y mx nx i with splitAt m i
  ... | inj₁ j = mx j
  ... | inj₂ j = nx j

module _ {a b c n} (A : Matrix a n) (B : Matrix b n) (C : Matrix c n) where
  private
    AC = vcat A C
    BC = vcat B C
    U = K AC ᵀ
    V = K BC ᵀ
    module Meet = Pullback fieldWeakKernel AC BC
    I = conditionedIntersection A B C

  -- A product of attainable marginal observations in any fixed C-fibre.
  Gluing : Set
  Gluing = ∀ x y → C observes x ≈ y →
    ∃ λ z → A observes z ≈ x × (B observes z ≈ y × C observes z ≈ y)

  private
    kernel-sum : Factors I C → ∀ d → Kernel C d →
      ∃ λ u → ∃ λ v → Kernel AC u × (Kernel BC v × (∀ i → d i ≡ u i + v i))
    kernel-sum contained d kd = u , v , ku , kv , splits
      where
      annihilates : ∀ r → Kernel (vcat U V) r → dot d r ≡ 0#
      annihilates r k = trans (dot-cong d (proj₂ span-I))
        (trans (dot-sym d (comb coef I))
          (trans (sym (dot-dot coef I d)) (dot-zeros coef _ (factor-kernel C I contained d kd))))
        where
        pair = Equivalence.to (stack-kernel U V r) k
        left = belongs AC r (proj₁ pair)
        right = belongs BC r (proj₂ pair)
        meet = Meet.intersection-factors (λ (_ : Fin.Fin 1) → proj₁ left) (λ _ → proj₁ right)
          (λ _ i → trans (sym (proj₂ left i)) (proj₂ right i))
        coef = proj₁ meet Fin.zero
        span-I : InRowSpan I r
        span-I = coef , λ i → trans (proj₂ left i) (sym (proj₂ meet Fin.zero i))

      coeff = proj₁ (row-factor (vcat U V) d annihilates)
      lu = Solve.nullity AC
      lv = Solve.nullity BC
      left-coeff : Row lu
      left-coeff i = coeff (i ↑ˡ lv)
      right-coeff : Row lv
      right-coeff i = coeff (lu ↑ʳ i)
      u = λ j → dot (K AC j) left-coeff
      v = λ j → dot (K BC j) right-coeff
      ku : Kernel AC u
      ku i = trans (dot-dot (AC i) (K AC) left-coeff)
        (trans (dot-sym _ left-coeff) (dot-zeros left-coeff _ (kernel-generators AC i)))
      kv : Kernel BC v
      kv i = trans (dot-dot (BC i) (K BC) right-coeff)
        (trans (dot-sym _ right-coeff) (dot-zeros right-coeff _ (kernel-generators BC i)))
      splits : ∀ i → d i ≡ u i + v i
      splits j = trans (proj₂ (row-factor (vcat U V) d annihilates) j)
        (trans (sum-split lu lv _)
          (cong₂ _+_
            (trans (sum-cong-≋ {lu} (λ i → cong (left-coeff i *_) (left-entry i j)))
              (dot-sym left-coeff (K AC j)))
            (trans (sum-cong-≋ {lv} (λ i → cong (right-coeff i *_) (right-entry i j)))
              (dot-sym right-coeff (K BC j)))))
        where
        left-entry : ∀ i j → vcat U V (i ↑ˡ lv) j ≡ U i j
        left-entry i j rewrite splitAt-↑ˡ lu i lv = refl
        right-entry : ∀ i j → vcat U V (lu ↑ʳ i) j ≡ V i j
        right-entry i j rewrite splitAt-↑ʳ lu lv i = refl

  glue : information A B C ≡ zero → Gluing
  glue no-info x y same = z , za , zb , zc
    where
    d = λ i → x i + - y i
    kd : Kernel C d
    kd i = trans (dot-sub (C i) x y)
      (trans (cong (_+ - dot (C i) y) (same i)) (-‿inverseʳ _))
    decomposition = kernel-sum (Equivalence.to (zero-information⇔contained A B C) no-info) d kd
    u = proj₁ decomposition
    v = proj₁ (proj₂ decomposition)
    data′ = proj₂ (proj₂ decomposition)
    ku = Equivalence.to (stack-kernel A C u) (proj₁ data′)
    kv = Equivalence.to (stack-kernel B C v) (proj₁ (proj₂ data′))
    splits = proj₂ (proj₂ data′)
    z = λ i → y i + v i

    za : A observes z ≈ x
    za i = ∙-cancelʳ (- dot (A i) y) _ _
      (trans (cong (_+ - dot (A i) y) (dot-add-right (A i) y v))
        (trans (swap-cancel (dot (A i) y) (dot (A i) v))
          (trans (sym (+-identityˡ _))
            (trans (cong (_+ dot (A i) v) (sym (proj₁ ku i)))
              (trans (sym (dot-add-right (A i) u v))
                (trans (dot-cong (A i) (λ j → sym (splits j))) (dot-sub (A i) x y)))))))

    zb : B observes z ≈ y
    zb i = trans (dot-add-right (B i) y v) (trans (cong (dot (B i) y +_) (proj₁ kv i)) (+-identityʳ _))

    zc : C observes z ≈ y
    zc i = trans (dot-add-right (C i) y v) (trans (cong (dot (C i) y +_) (proj₂ kv i)) (+-identityʳ _))

  gluing⇒zero : Gluing → information A B C ≡ zero
  gluing⇒zero gluing = Equivalence.from (zero-information⇔contained A B C)
    (factor C I (determines⇒kernel C I determines))
    where
    determines : Determines C I
    determines x y e = λ i → trans (sym (left i)) (right i)
      where
      result = gluing x y e
      z = proj₁ result
      left = factors⇒determines AC I (Meet.preimage , λ _ _ → refl) z x
        (stack-observes A C z x (proj₁ (proj₂ result))
          (λ i → trans (proj₂ (proj₂ (proj₂ result)) i) (sym (e i))))
      right = factors⇒determines BC I (Meet.rightCoefficients , Meet.agrees) z y
        (stack-observes B C z y (proj₁ (proj₂ (proj₂ result))) (proj₂ (proj₂ (proj₂ result))))

  zero-information⇔gluing : (information A B C ≡ zero) ⇔ Gluing
  zero-information⇔gluing = mk⇔ glue gluing⇒zero
