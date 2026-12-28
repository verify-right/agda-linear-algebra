{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.LogicalSupport {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; _+_)
open import Data.Nat.Properties using (+-assoc; +-comm; +-cancelˡ-≡; +-cancelʳ-≡; +-identityʳ; ≤-antisym)
open import Data.Fin.Base as Fin using (_↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; join-splitAt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (semiring; 0#; +-cong; +-identityˡ)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; dot-sym; rank-transpose)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-factor)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel; rank-equality⇔factors)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.Factorization isField _≟_ inverse
  using (Factors; factor?; Separates; comb)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; generator-rank; kernel-generators; Coord; generators-span)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (∙-transpose; ∙-assoc; ∙-congˡ; ∙-congʳ; zero-right)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-same-kernel; rel-kernel)
open import LinearAlgebra.Grassmann isField inverse nontrivial using (grassmann)
open import LinearAlgebra.BivariantRank isField inverse nontrivial using (relativeRank)
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Freyd.RowIntersection Field using (module Pullback)
open import Freyd.Cokernel semiring using (sum-split; stack)
open import Freyd.Kernel Field using (hcat; colL; colR; colL-hcat; colR-hcat; split-product)
open import Matrix.Base semiring using (O; I; ·-zeroʳ; ·-identityʳ; delta-left; delta-right)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to zeros)

private
  rank : ∀ {m n} → Matrix m n → ℕ
  rank = Solve.rank

  Id : ∀ n → Matrix n n
  Id n = I {n}

  -- The coordinate block after ordering the ambient coordinates by support.
  embed : ∀ {m e o} → Matrix m e → Matrix m (e + o)
  embed M = hcat M O

  embed-rank : ∀ {m e o} (M : Matrix m e) → rank (embed {o = o} M) ≡ rank M
  embed-rank {m} {e} {o} M = trans (sym (rank-transpose (embed {o = o} M)))
    (trans (rank-same-kernel (embed M ᵀ) (M ᵀ) to from) (rank-transpose M))
    where
    to : ∀ x → Kernel (embed {o = o} M ᵀ) x → Kernel (M ᵀ) x
    to x k j = trans (dot-sym ((M ᵀ) j) x)
      (trans (sym (dot-cong x (λ i → colL-hcat M (O {m} {o}) i j)))
        (trans (dot-sym x ((embed M ᵀ) (j ↑ˡ o))) (k (j ↑ˡ o))))
    from : ∀ x → Kernel (M ᵀ) x → Kernel (embed {o = o} M ᵀ) x
    from x k j with splitAt e j
    ... | inj₁ l = k l
    ... | inj₂ _ = trans (dot-sym (λ _ → 0#) x)
                       (trans (sum-cong-≋ {m} (λ i → CommutativeRing.zeroʳ Field (x i))) (zeros m))

module Certificate {e o m b : ℕ} (d : Matrix (e + o) m) (B : Matrix b (e + o))
  (chain : ∀ i j → (B ∙ d) i j ≡ 0#) where

  private
    E : Matrix e (e + o)
    E = embed (Id e)
    inside-d : Matrix e m
    inside-d i j = d (i ↑ˡ o) j
    outside-d : Matrix o m
    outside-d i j = d (e ↑ʳ i) j
    outside-B = colR {p = e} B
    inside-B = colL {q = o} B
    restricted-kernel = K (inside-d ᵀ) ᵀ
    V = embed {o = o} restricted-kernel
    module Boundary = Pullback fieldWeakKernel B E
    W = Boundary.intersection

    supported : Row (e + o) → Set
    supported v = ∀ j → v (e ↑ʳ j) ≡ 0#

    cycles-support : ∀ i → supported (V i)
    cycles-support i j = colR-hcat restricted-kernel (O {_} {o}) i j

    supported-product : ∀ {p} (M : Matrix p (e + o)) →
      (∀ i → supported (M i)) → ∀ i j →
      (M ∙ d) i j ≡ (colL {q = o} M ∙ inside-d) i j
    supported-product M support i j = trans (sum-split e o _)
      (trans (+-cong refl
        (trans (sum-cong-≋ {o} (λ l → trans (cong (λ x → CommutativeRing._*_ Field x (outside-d l j)) (support i l))
          (CommutativeRing.zeroˡ Field _))) (zeros o)))
        (CommutativeRing.+-identityʳ Field _))

    cycles-zero : ∀ i j → (V ∙ d) i j ≡ 0#
    cycles-zero i j = trans (supported-product V cycles-support i j)
      (trans (∙-congˡ inside-d (colL-hcat restricted-kernel (O {_} {o})) i j)
        (trans (dot-sym (restricted-kernel i) ((inside-d ᵀ) j))
          (kernel-generators (inside-d ᵀ) j i)))

    cycle-span : ∀ {p} (M : Matrix p (e + o)) → (∀ i → supported (M i)) →
      (∀ i j → (M ∙ d) i j ≡ 0#) → Factors M V
    cycle-span M support killed = (λ i k → dot (Coord (inside-d ᵀ) k) (colL {q = o} M i)) , equality
      where
      restriction-kernel : ∀ i → Kernel (inside-d ᵀ) (colL {q = o} M i)
      restriction-kernel i j = trans (dot-sym ((inside-d ᵀ) j) (colL {q = o} M i))
        (trans (sym (supported-product M support i j)) (killed i j))
      lift : ∀ i j → M i (j ↑ˡ o) ≡ comb (λ k → dot (Coord (inside-d ᵀ) k) (colL {q = o} M i)) V (j ↑ˡ o)
      lift i j = trans (sym (generators-span (inside-d ᵀ) (colL {q = o} M i) (restriction-kernel i) j))
        (trans (dot-sym (K (inside-d ᵀ) j) _)
          (dot-cong _ (λ k → sym (colL-hcat restricted-kernel (O {_} {o}) k j))))
      zero-out : ∀ i j → M i (e ↑ʳ j) ≡ comb (λ k → dot (Coord (inside-d ᵀ) k) (colL {q = o} M i)) V (e ↑ʳ j)
      zero-out i j = trans (support i j) (sym (trans
        (sum-cong-≋ {Solve.nullity (inside-d ᵀ)} (λ k → trans (cong (CommutativeRing._*_ Field (dot (Coord (inside-d ᵀ) k) (colL {q = o} M i))) (cycles-support k j))
          (CommutativeRing.zeroʳ Field _))) (zeros (Solve.nullity (inside-d ᵀ)))))
      equality : ∀ i j → M i j ≡ comb (λ k → dot (Coord (inside-d ᵀ) k) (colL {q = o} M i)) V j
      equality i j = go (splitAt e j) (join-splitAt e o j)
        where
        P : Fin.Fin (e + o) → Set
        P l = M i l ≡ comb (λ k → dot (Coord (inside-d ᵀ) k) (colL {q = o} M i)) V l
        go : ∀ (s : Fin.Fin e ⊎ Fin.Fin o) → Fin.join e o s ≡ j → P j
        go (inj₁ l) p = subst P p (lift i l)
        go (inj₂ l) p = subst P p (zero-out i l)

    boundary-support : ∀ i → supported (W i)
    boundary-support i j = trans (Boundary.agrees i (e ↑ʳ j))
      (trans (sum-cong-≋ {e} (λ l → trans (cong (CommutativeRing._*_ Field (Boundary.rightCoefficients i l))
        (colR-hcat (Id e) (O {e} {o}) l j)) (CommutativeRing.zeroʳ Field _))) (zeros e))

    boundary-zero : ∀ i j → (W ∙ d) i j ≡ 0#
    boundary-zero i j = trans (∙-assoc Boundary.preimage B d i j)
      (zero-right Boundary.preimage chain i j)

    boundary-in-cycles : Factors W V
    boundary-in-cycles = cycle-span W boundary-support boundary-zero

    outside-coordinate : Matrix (e + o) o
    outside-coordinate = stack O (Id o)

    outside-product : ∀ {p} (M : Matrix p (e + o)) →
      ∀ i j → (M ∙ outside-coordinate) i j ≡ colR {p = e} M i j
    outside-product M i j = trans (split-product M O (Id o) i j)
      (trans (+-cong (·-zeroʳ (colL {q = o} M) i j) (·-identityʳ (colR {p = e} M) i j)) (+-identityˡ _))

    E-kernel0 : ∀ x → Kernel E x → ∀ i → x (i ↑ˡ o) ≡ 0#
    E-kernel0 x k i = trans (sym (delta-left i (λ l → x (l ↑ˡ o))))
      (trans (sym (trans (sum-split e o _)
        (trans (+-cong
          (sum-cong-≋ {e} (λ l → cong (λ z → CommutativeRing._*_ Field z (x (l ↑ˡ o))) (colL-hcat (Id e) (O {e} {o}) i l)))
          (trans (sum-cong-≋ {o} (λ l → trans (cong (λ z → CommutativeRing._*_ Field z (x (e ↑ʳ l)))
            (colR-hcat (Id e) (O {e} {o}) i l)) (CommutativeRing.zeroˡ Field _))) (zeros o)))
          (CommutativeRing.+-identityʳ Field _)))) (k i))

    outside-kernel : ∀ i j → (E ∙ outside-coordinate) i j ≡ 0#
    outside-kernel i j = trans (outside-product E i j) (colR-hcat (Id e) (O {e} {o}) i j)

    outside-rank : relativeRank B E ≡ rank outside-B
    outside-rank = trans (sym (rank-transpose (B ∙ K E)))
      (trans (≤-antisym (rank-factor (outside-B ᵀ) ((B ∙ K E) ᵀ) (tail-K ᵀ , to-tail))
                       (rank-factor ((B ∙ K E) ᵀ) (outside-B ᵀ) (coords ᵀ , from-tail)))
        (rank-transpose outside-B))
      where
      tail-K : Matrix o (Solve.nullity E)
      tail-K i j = K E (e ↑ʳ i) j
      coords = Coord E ∙ outside-coordinate

      trim : ∀ i j → (B ∙ K E) i j ≡ (outside-B ∙ tail-K) i j
      trim i j = trans (sum-split e o _)
        (trans (+-cong (trans (sum-cong-≋ {e} (λ l → trans
          (cong (CommutativeRing._*_ Field (B i (l ↑ˡ o)))
            (E-kernel0 (λ k → K E k j) (λ k → kernel-generators E k j) l))
          (CommutativeRing.zeroʳ Field _))) (zeros e)) refl) (+-identityˡ _))

      to-tail : ∀ i j → ((B ∙ K E) ᵀ) i j ≡ ((tail-K ᵀ) ∙ (outside-B ᵀ)) i j
      to-tail i j = trans (trim j i) (∙-transpose outside-B tail-K i j)

      from-tail : ∀ i j → (outside-B ᵀ) i j ≡ ((coords ᵀ) ∙ ((B ∙ K E) ᵀ)) i j
      from-tail i j = trans (sym (outside-product B j i))
        (trans (∙-congʳ B (λ l k → sym (generators-span E (λ r → outside-coordinate r k)
          (λ r → outside-kernel r k) l)) j i)
          (trans (sym (∙-assoc B (K E) coords j i)) (∙-transpose (B ∙ K E) coords i j)))

  cycleGenerators = V
  boundaryGenerators = W
  restrictedBoundary = inside-d
  outsideBoundaries = outside-B

  cycle-generators-supported : ∀ i → supported (cycleGenerators i)
  cycle-generators-supported = cycles-support

  cycle-generators-closed : ∀ i j → (cycleGenerators ∙ d) i j ≡ 0#
  cycle-generators-closed = cycles-zero

  cycle-generators-complete : ∀ {p} (M : Matrix p (e + o)) → (∀ i → supported (M i)) →
    (∀ i j → (M ∙ d) i j ≡ 0#) → Factors M cycleGenerators
  cycle-generators-complete = cycle-span

  logicalDimension : ℕ
  logicalDimension = relativeRank V W

  logical-dimension : rank W + logicalDimension ≡ rank V
  logical-dimension = trans (sym (rel-kernel V W))
    (Equivalence.from (rank-equality⇔factors V W) boundary-in-cycles)

  private
    cycle-rank : rank V + rank inside-d ≡ e
    cycle-rank = trans (cong (_+ rank inside-d)
      (trans (embed-rank restricted-kernel) (trans (rank-transpose (K (inside-d ᵀ))) (generator-rank (inside-d ᵀ)))))
      (trans (+-comm (Solve.nullity (inside-d ᵀ)) (rank inside-d))
        (trans (cong (_+ Solve.nullity (inside-d ᵀ)) (sym (rank-transpose inside-d)))
          (Solve.rank-nullity (inside-d ᵀ))))

    boundary-rank : rank W + rank outside-B ≡ rank B
    boundary-rank = +-cancelʳ-≡ (rank E) _ _
      (trans (swap-natural (rank W) (rank outside-B) (rank E))
        (trans (cong (rank W +_)
          (trans (cong (rank E +_) (sym outside-rank)) (sym (rel-kernel B E))))
          (trans (+-comm (rank W) (rank (vcat B E))) (grassmann B E))))
      where
      swap-natural : ∀ a b c → (a + b) + c ≡ a + (c + b)
      swap-natural a b c = trans (+-assoc a b c) (cong (a +_) (+-comm b c))

  support-rank-law : (logicalDimension + rank inside-d) + rank B ≡ e + rank outside-B
  support-rank-law = trans (cong ((logicalDimension + rank inside-d) +_) (sym boundary-rank))
    (trans (sym (+-assoc (logicalDimension + rank inside-d) (rank W) (rank outside-B)))
      (cong (_+ rank outside-B) (trans (exchange (logicalDimension) (rank inside-d) (rank W))
        (trans (cong (_+ rank inside-d) logical-dimension) cycle-rank))))
    where
    exchange : ∀ a b c → (a + b) + c ≡ (c + a) + b
    exchange a b c = trans (+-comm (a + b) c) (sym (+-assoc c a b))

  record LogicalOperator : Set where
    field
      vector : Row (e + o)
      in-support : supported vector
      cycle : ∀ j → dot vector ((d ᵀ) j) ≡ 0#
      separation : Separates B vector

  positive⇒logical : logicalDimension ≢ zero → LogicalOperator
  positive⇒logical positive with factor? B V
  ... | inj₂ (i , separates) = record
    { vector = V i
    ; in-support = cycles-support i
    ; cycle = cycles-zero i
    ; separation = separates }
  ... | inj₁ (u , relates) = ⊥-elim (positive vanished)
    where
    v = colL {q = o} V
    in-E : ∀ i j → V i j ≡ (v ∙ E) i j
    in-E i j = go (splitAt e j) (join-splitAt e o j)
      where
      P : Fin.Fin (e + o) → Set
      P l = V i l ≡ (v ∙ E) i l
      go : ∀ (s : Fin.Fin e ⊎ Fin.Fin o) → Fin.join e o s ≡ j → P j
      go (inj₁ l) p = subst P p (sym (trans
        (sum-cong-≋ {e} (λ k → cong (CommutativeRing._*_ Field (v i k))
          (colL-hcat (Id e) (O {e} {o}) k l))) (delta-right l (v i))))
      go (inj₂ l) p = subst P p (trans (cycles-support i l) (sym (trans
        (sum-cong-≋ {e} (λ k → trans (cong (CommutativeRing._*_ Field (v i k))
          (colR-hcat (Id e) (O {e} {o}) k l)) (CommutativeRing.zeroʳ Field _))) (zeros e))))
    f = Boundary.intersection-factors u v (λ i j → trans (sym (relates i j)) (in-E i j))
    in-W : Factors V W
    in-W = proj₁ f , λ i j → trans (relates i j) (sym (proj₂ f i j))
    vanished : logicalDimension ≡ zero
    vanished = +-cancelˡ-≡ (rank W) _ _
      (trans (sym (rel-kernel V W))
        (trans swap-rank (trans (Equivalence.from (rank-equality⇔factors W V) in-W)
          (sym (+-identityʳ (rank W))))))
      where
      swap-rank : rank (vcat V W) ≡ rank (vcat W V)
      swap-rank = rank-same-kernel (vcat V W) (vcat W V)
        (λ x k → let v , w = Equivalence.to (stack-kernel V W x) k
                 in Equivalence.from (stack-kernel W V x) (w , v))
        (λ x k → let w , v = Equivalence.to (stack-kernel W V x) k
                 in Equivalence.from (stack-kernel V W x) (v , w))
