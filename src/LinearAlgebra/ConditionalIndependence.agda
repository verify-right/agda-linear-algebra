{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ConditionalIndependence {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; _+_; _*_; _^_)
open import Data.Nat.Properties using (+-assoc; +-comm; +-cancelˡ-≡; +-cancelʳ-≡; ≤-antisym; ≤-reflexive; ^-distribˡ-+-*)
open import Data.Fin.Base using (splitAt)
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using ([_,_]; inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; dot; module Solve)
open import LinearAlgebra.AffineSolve isField _≟_ inverse nontrivial using (Solution)
open import LinearAlgebra.SolutionCount isField inverse nontrivial using (solution?; solution-count)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.RankMono isField inverse nontrivial using (power-cancel)
open import LinearAlgebra.ConditionalMutualInformation isField inverse nontrivial
  using (information; zero-information⇔rank-additive)
open import LinearAlgebra.ConditionalGluing isField inverse nontrivial using (glue)
open import Counting.FunctionCount using (countF)

private
  observe : ∀ {m n} → Matrix m n → Row n → Row m
  observe M x i = dot (M i) x

  pair : ∀ {m p} → Row m → Row p → Row (m + p)
  pair {m} u v i = [ u , v ] (splitAt m i)

  stack-solution : ∀ {m p n} (M : Matrix m n) (N : Matrix p n) (s : Row m) (t : Row p) (x : Row n) →
    Solution M s x → Solution N t x → Solution (stackM M N) (pair s t) x
  stack-solution {m} M N s t x u v i with splitAt m i
  ... | inj₁ j = u j
  ... | inj₂ j = v j

  count : ∀ {m n} → Matrix m n → Row m → ℕ
  count M t = countF (solution? M t)

  exchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  exchange a b c d = trans (+-assoc a b (c + d))
    (trans (cong (a +_) (trans (sym (+-assoc b c d))
      (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
      (sym (+-assoc a c (b + d))))

module _ {a b c n} (A : Matrix a n) (B : Matrix b n) (C : Matrix c n) where
  private
    AC = stackM A C
    BC = stackM B C
    ABC = stackM A BC

    R = Solve.rank ABC + Solve.rank C
    S = Solve.rank AC + Solve.rank BC
    U = Solve.nullity ABC + Solve.nullity C
    V = Solve.nullity AC + Solve.nullity BC

    rank-nullity-sum : ∀ {m p} (M : Matrix m n) (N : Matrix p n) →
      (Solve.rank M + Solve.rank N) + (Solve.nullity M + Solve.nullity N) ≡ n + n
    rank-nullity-sum M N = trans (exchange (Solve.rank M) (Solve.rank N) (Solve.nullity M) (Solve.nullity N))
      (cong₂ _+_ (Solve.rank-nullity M) (Solve.rank-nullity N))

    from-nullity : U ≡ V → S ≡ R
    from-nullity e = +-cancelʳ-≡ V S R (trans (rank-nullity-sum AC BC)
      (trans (sym (rank-nullity-sum ABC C)) (cong (R +_) e)))

    from-rank : S ≡ R → U ≡ V
    from-rank e = +-cancelˡ-≡ R U V (trans (rank-nullity-sum ABC C)
      (trans (sym (rank-nullity-sum AC BC)) (cong (_+ V) e)))

  -- Under uniform input, cross-multiplication cancels the common fibre size.
  -- x and y range over a shared C-fibre and enumerate all attainable marginal pairs.
  ConditionalIndependence : Set
  ConditionalIndependence = ∀ x y → (∀ i → observe C x i ≡ observe C y i) →
    count ABC (pair (observe A x) (pair (observe B y) (observe C y))) * count C (observe C y)
    ≡ count AC (pair (observe A x) (observe C y)) * count BC (pair (observe B y) (observe C y))

  private
    joint-count : ∀ x y z → Solution ABC (pair (observe A x) (pair (observe B y) (observe C y))) z →
      count ABC (pair (observe A x) (pair (observe B y) (observe C y))) * count C (observe C y) ≡ q ^ U
    joint-count x y z witness = trans
      (cong₂ _*_ (solution-count ABC _ z witness) (solution-count C _ y (λ _ → refl)))
      (sym (^-distribˡ-+-* q (Solve.nullity ABC) (Solve.nullity C)))

    marginal-count : ∀ x y → (∀ i → observe C x i ≡ observe C y i) →
      count AC (pair (observe A x) (observe C y)) * count BC (pair (observe B y) (observe C y)) ≡ q ^ V
    marginal-count x y same = trans
      (cong₂ _*_ (solution-count AC _ x (stack-solution A C _ _ x (λ _ → refl) same))
        (solution-count BC _ y (stack-solution B C _ _ y (λ _ → refl) (λ _ → refl))))
      (sym (^-distribˡ-+-* q (Solve.nullity AC) (Solve.nullity BC)))

  zero-information⇒independent : information A B C ≡ zero → ConditionalIndependence
  zero-information⇒independent e x y same =
    trans (joint-count x y z witness)
      (trans (cong (q ^_) (from-rank (Equivalence.to (zero-information⇔rank-additive A B C) e)))
        (sym (marginal-count x y same)))
    where
    result = glue A B C e x y same
    z = proj₁ result
    witness = stack-solution A BC _ _ z (proj₁ (proj₂ result))
      (stack-solution B C _ _ z (proj₁ (proj₂ (proj₂ result))) (proj₂ (proj₂ (proj₂ result))))

  independent⇒zero-information : ConditionalIndependence → information A B C ≡ zero
  independent⇒zero-information independent =
    Equivalence.from (zero-information⇔rank-additive A B C)
      (from-nullity (≤-antisym (power-cancel U V (≤-reflexive same-powers))
                              (power-cancel V U (≤-reflexive (sym same-powers)))))
    where
    x : Row n
    x _ = 𝟘
    same-powers : q ^ U ≡ q ^ V
    same-powers = trans (sym (joint-count x x x
      (stack-solution A BC _ _ x (λ _ → refl)
        (stack-solution B C _ _ x (λ _ → refl) (λ _ → refl)))))
      (trans (independent x x (λ _ → refl)) (marginal-count x x (λ _ → refl)))

  zero-information⇔conditional-independence : (information A B C ≡ zero) ⇔ ConditionalIndependence
  zero-information⇔conditional-independence = mk⇔ zero-information⇒independent independent⇒zero-information
