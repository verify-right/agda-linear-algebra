{-# OPTIONS --safe --without-K #-}
-- Skeleton (CUR) reconstruction and two-sided certificates from a nonzero minor.
--
-- Let A be m × n over a commutative ring, p : Vec (Fin r) rows and q : Vec (Fin r) columns, and
-- S = A[p,q] with det S · u = 1 (a nonzero minor over a field). Write xᵢ(v) = u·det(S with row i
-- replaced by v) (`Matrix.RowCramer.coefficient`).
--   * `bordered-vanishing`: if the bordered (1+r) × (1+r) minor [[z, vᵀ], [w, S]] has determinant 0
--     then z = Σᵢ xᵢ(v)·wᵢ. Proof: expand det in its first row (`Matrix.Adjugate.row-linear`);
--     rows 1.. repeat (`repeated-rows`); the cofactor of z is det S (`D-shear`, `det-block`);
--     `row-combination` eliminates the other cofactors.
--   * `skeleton`: if every (1+r) × (1+r) minor of A on rows i∷p and columns j∷q vanishes (rank A = r),
--     A i j = Σ_b xᵦ(A i ∘ q)·A (p b) j, i.e. A = A[:,q]·S⁻¹·A[p,:] with S⁻¹ = u·adj S.
--   * `certificate`: L·A·R = I_r for L = row selection p, R = column selection q composed with
--     u·adj S (no rank hypothesis): the two-sided certificate of BC-2.
-- Lean lead (statement shape only): openai_math `lean/OAI/NumberTheory/Transcendence/MatrixApprox/Factor.lean`,
-- `exists_maxMinor`, `MaxMinor.small_left`, `MaxMinor.small_right`.
-- Reference: S. A. Goreinov, E. E. Tyrtyshnikov, N. L. Zamarashkin, "A theory of pseudoskeleton approximations",
-- Linear Algebra Appl. 261 (1997), 1–21; classical fact: a matrix of rank r equals C·W⁻¹·R for an r × r nonsingular
-- submatrix W (e.g. R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., §0.8).
open import Algebra.Bundles using (CommutativeRing; Ring)
module Matrix.SkeletonReconstruction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; suc)
import Data.Nat.Base as Nat
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base using (Vec; _∷_; lookup; tabulate; map; _[_]≔_)
import Data.Vec.Properties as VP
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Properties.RingWithoutOne (Ring.ringWithoutOne ring) using (+-cancelʳ)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; I; sum; sum-cong-≋; sum-zero; ·-assoc; delta-left; delta-right)
open import Matrix.Selection semiring using (rowsAt; colsAt; select)
open import Matrix.Determinant R using (det; D; det-cong)
open import Matrix.Adjugate R using (adj; row-linear; unit; repeated-rows)
open import LinearAlgebra.UnitTriangularInverse R using (det-unit-inverse)
open import Matrix.Determinant.Block R using (D-shear; D-cong; unit-first; sheared)
open import Matrix.RowCramer R using (coefficient; row-combination; left-inverse)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)

-- The minor [[z, vᵀ], [w, S]].
bordered : ∀ {r} → Carrier → (Fin r → Carrier) → (Fin r → Carrier) → Matrix r r → Matrix (suc r) (suc r)
bordered z v w S Fin.zero Fin.zero = z
bordered z v w S Fin.zero (Fin.suc c) = v c
bordered z v w S (Fin.suc b) = lower (w b) (S b)
  where
  lower : ∀ {n} → Carrier → (Fin n → Carrier) → Fin (suc n) → Carrier
  lower x f Fin.zero = x
  lower x f (Fin.suc j) = f j

module _ {r : ℕ} (S : Matrix r r) (z : Carrier) (v w : Fin r → Carrier) where
  private
    N : Matrix (suc r) (suc r)
    N = bordered z v w S

    T : Vec (Fin (suc r) → Carrier) r
    T = tabulate (λ b → N (Fin.suc b))

    f : (Fin (suc r) → Carrier) → Carrier
    f x = D (x ∷ T)

    G : Fin (suc r) → Carrier
    G c = f (unit c)

    Y : Fin r → Carrier
    Y a = G (Fin.suc a)

    sum-suc : ∀ {n} (h : Fin (suc n) → Carrier) → sum {suc n} h ≈ h Fin.zero + sum {n} (λ a → h (Fin.suc a))
    sum-suc h = refl

    -- f is linear: f x = Σ xᶜ·Gᶜ.
    f-linear : ∀ x → f x ≈ sum {suc r} (λ c → x c * G c)
    f-linear x = row-linear (tabulate N) Fin.zero x

    -- f vanishes on the other rows of N (a repeated row).
    f-repeat : ∀ b → f (N (Fin.suc b)) ≈ 0#
    f-repeat b = P.subst (λ t → D (N (Fin.suc b) ∷ t) ≈ 0#) (P.sym (VP.tabulate-∘ N Fin.suc)) (repeated-rows N w′ {Fin.zero} {Fin.suc b} Nat.z<s hit)
      where
      w′ : Vec (Fin (suc r)) (suc r)
      w′ = tabulate (λ i → i) [ Fin.zero ]≔ Fin.suc b
      hit : lookup w′ Fin.zero P.≡ lookup w′ (Fin.suc b)
      hit = P.sym (VP.lookup∘tabulate Fin.suc b)

    -- The cofactor of z is det S: shear the rows below by multiples of e₀, then expand.
    cs : Vec Carrier r
    cs = tabulate (λ b → - N (Fin.suc b) Fin.zero)

    Z : Vec (Fin (suc r) → Carrier) r
    Z = sheared (I Fin.zero) cs T

    Z-lookup : ∀ i l → lookup Z i l P.≡ (N (Fin.suc i) l + (- N (Fin.suc i) Fin.zero) * I Fin.zero l)
    Z-lookup i l = P.trans (P.cong (λ g → g l) (VP.lookup-zipWith (λ c (x : Fin (suc r) → Carrier) l′ → x l′ + c * I Fin.zero l′) i cs T))
      (P.cong₂ (λ (t : Fin (suc r) → Carrier) c → t l + c * I Fin.zero l) (VP.lookup∘tabulate (λ b → N (Fin.suc b)) i) (VP.lookup∘tabulate (λ b → - N (Fin.suc b) Fin.zero) i))

    drop : (Fin (suc r) → Carrier) → Fin r → Carrier
    drop x j = x (Fin.suc j)

    G0-det : G Fin.zero ≈ det S
    G0-det = trans (sym (D-shear (I Fin.zero) cs T)) (trans (unit-first Z first-zero) (D-cong (map drop Z) (tabulate S) drop-S))
      where
      first-zero : ∀ i → lookup Z i Fin.zero ≈ 0#
      first-zero i = trans (reflexive (Z-lookup i Fin.zero)) (trans (+-cong refl (*-identityʳ _)) (-‿inverseʳ _))
      drop-S : ∀ i l → lookup (map drop Z) i l ≈ lookup (tabulate S) i l
      drop-S i l = begin
        lookup (map drop Z) i l                         ≡⟨ P.cong (λ g → g l) (VP.lookup-map i drop Z) ⟩
        lookup Z i (Fin.suc l)                          ≡⟨ Z-lookup i (Fin.suc l) ⟩
        N (Fin.suc i) (Fin.suc l) + (- N (Fin.suc i) Fin.zero) * 0#  ≈⟨ +-cong refl (zeroʳ _) ⟩
        S i l + 0#                                      ≈⟨ +-identityʳ _ ⟩
        S i l                                           ≡⟨ P.sym (P.cong (λ g → g l) (VP.lookup∘tabulate S i)) ⟩
        lookup (tabulate S) i l                         ∎

    E0 : det (bordered z v w S) ≈ 0# → z * G Fin.zero + sum {r} (λ a → v a * Y a) ≈ 0#
    E0 hN = trans (sym (f-linear (N Fin.zero))) hN

    Eb : ∀ b → w b * G Fin.zero + sum {r} (λ a → S b a * Y a) ≈ 0#
    Eb b = trans (sym (f-linear (N (Fin.suc b)))) (f-repeat b)

  -- The unnormalised coefficients depend only on S and w.
  bordered-coeff : Fin r → Carrier
  bordered-coeff a = Y a * (- 1#)

  bordered-span : det (bordered z v w S) ≈ 0# →
    sum {r} (λ a → v a * bordered-coeff a) ≈ det S * z
  bordered-span h = +-cancelʳ t _ _
    (trans (+-congʳ lhs) (trans cancel (sym rhs)))
    where
    t = sum {r} (λ a → v a * Y a)
    lhs : sum {r} (λ a → v a * bordered-coeff a) ≈ t * (- 1#)
    lhs = trans (sum-cong-≋ (λ a → sym (*-assoc (v a) (Y a) (- 1#))))
      (sym (*-distribʳ-sum (- 1#) (λ a → v a * Y a)))
    cancel : t * (- 1#) + t ≈ 0#
    cancel = trans (+-congˡ (sym (*-identityʳ t)))
      (trans (sym (distribˡ t (- 1#) 1#)) (trans (*-congˡ (-‿inverseˡ 1#)) (zeroʳ t)))
    rhs : det S * z + t ≈ 0#
    rhs = trans (+-congʳ (trans (*-comm _ _) (*-congˡ (sym G0-det)))) (E0 h)

  -- The bordered minor vanishes iff z = Σ xᵦ wᵦ.
  bordered-vanishing : ∀ {u} → det S * u ≈ 1# → det (bordered z v w S) ≈ 0# → z ≈ sum {r} (λ b → coefficient S u v b * w b)
  bordered-vanishing {u} du hN = begin
    z                       ≈⟨ sym (*-identityʳ z) ⟩
    z * 1#                  ≈⟨ *-congˡ (sym du) ⟩
    z * (d * u)             ≈⟨ sym (*-assoc z d u) ⟩
    (z * d) * u             ≈⟨ *-congʳ zd ⟩
    (d * Tc) * u             ≈⟨ solve 3 (λ d t u → (d :* t) :* u := t :* (d :* u)) refl d Tc u ⟩
    Tc * (d * u)             ≈⟨ *-congˡ du ⟩
    Tc * 1#                  ≈⟨ *-identityʳ Tc ⟩
    Tc                       ∎
    where
    d = det S
    x : Fin r → Carrier
    x = coefficient S u v
    G0 = G Fin.zero
    Tc = sum {r} (λ b → x b * w b)
    VY = sum {r} (λ a → v a * Y a)
    W = sum {r} (λ b → x b * sum {r} (λ a → S b a * Y a))
    Vm : Matrix 1 r
    Vm _ b = x b
    Ym : Matrix r 1
    Ym a _ = Y a

    VY≈W : VY ≈ W
    VY≈W = trans (sum-cong-≋ {r} (λ a → *-congʳ (sym (row-combination S du v a)))) (·-assoc Vm S Ym Fin.zero Fin.zero)

    TG : G0 * Tc ≈ sum {r} (λ b → x b * (w b * G0))
    TG = trans (*-distribˡ-sum {r} G0 (λ b → x b * w b))
      (sum-cong-≋ {r} (λ b → solve 3 (λ g x w → g :* (x :* w) := x :* (w :* g)) refl G0 (x b) (w b)))

    combined : sum {r} (λ b → x b * (w b * G0)) + W ≈ 0#
    combined = begin
      sum {r} (λ b → x b * (w b * G0)) + W
        ≈⟨ sym (∑-distrib-+ (λ b → x b * (w b * G0)) (λ b → x b * sum {r} (λ a → S b a * Y a))) ⟩
      sum {r} (λ b → x b * (w b * G0) + x b * sum {r} (λ a → S b a * Y a))
        ≈⟨ sum-cong-≋ {r} (λ b → sym (distribˡ (x b) _ _)) ⟩
      sum {r} (λ b → x b * (w b * G0 + sum {r} (λ a → S b a * Y a)))
        ≈⟨ sum-cong-≋ {r} (λ b → trans (*-congˡ (Eb b)) (zeroʳ _)) ⟩
      sum {r} (λ _ → 0#)
        ≈⟨ sum-zero r ⟩
      0# ∎

    zG : z * G0 ≈ G0 * Tc
    zG = +-cancelʳ VY _ _ (begin
      z * G0 + VY      ≈⟨ E0 hN ⟩
      0#               ≈⟨ sym combined ⟩
      sum {r} (λ b → x b * (w b * G0)) + W ≈⟨ +-cong (sym TG) (sym VY≈W) ⟩
      G0 * Tc + VY      ∎)

    zd : z * d ≈ d * Tc
    zd = trans (*-congˡ (sym G0≈d)) (trans zG (*-congʳ G0≈d))
      where G0≈d = G0-det

-- The r × r minor of A on rows p and columns q.
minor : ∀ {m n r} → Matrix m n → Vec (Fin m) r → Vec (Fin n) r → Matrix r r
minor A p q a b = A (lookup p a) (lookup q b)

private
  border : ∀ {m n r} (A : Matrix m n) (p : Vec (Fin m) r) (q : Vec (Fin n) r) i j →
    bordered (A i j) (λ a → A i (lookup q a)) (λ b → A (lookup p b) j) (minor A p q) ≋ minor A (i ∷ p) (j ∷ q)
  border A p q i j Fin.zero Fin.zero = refl
  border A p q i j Fin.zero (Fin.suc c) = refl
  border A p q i j (Fin.suc b) Fin.zero = refl
  border A p q i j (Fin.suc b) (Fin.suc c) = refl

-- Clearing the minor determinant avoids both division and cancellation.
coordinates : ∀ {m n r} (A : Matrix m n) (p : Vec (Fin m) r) (q : Vec (Fin n) r) → Matrix r n
coordinates A p q b j = bordered-coeff (minor A p q) 0# (λ _ → 0#) (λ a → A (lookup p a) j) b

scaled-skeleton : ∀ {m n r} (A : Matrix m n) (p : Vec (Fin m) r) (q : Vec (Fin n) r) →
  (∀ i j → det (minor A (i ∷ p) (j ∷ q)) ≈ 0#) →
  (λ i b → A i (lookup q b)) · coordinates A p q ≋ (λ i j → det (minor A p q) * A i j)
scaled-skeleton A p q h i j = bordered-span (minor A p q) (A i j) (λ a → A i (lookup q a))
  (λ b → A (lookup p b) j) (trans (det-cong (border A p q i j)) (h i j))

-- Skeleton reconstruction: a nonzero r × r minor and vanishing (1+r) × (1+r) minors around it.
skeleton : ∀ {m n r} (A : Matrix m n) (p : Vec (Fin m) r) (q : Vec (Fin n) r) {u} →
  det (minor A p q) * u ≈ 1# →
  (∀ i j → det (minor A (i ∷ p) (j ∷ q)) ≈ 0#) →
  ∀ i j → A i j ≈ sum {r} (λ b → coefficient (minor A p q) u (λ a → A i (lookup q a)) b * A (lookup p b) j)
skeleton A p q du bordered-zero i j = bordered-vanishing (minor A p q) (A i j) (λ a → A i (lookup q a))
  (λ b → A (lookup p b) j) du (trans (det-cong (border A p q i j)) (bordered-zero i j))

-- The coefficients are the entries of (row of A on q) · (u·adj S).
coefficient-adj : ∀ {n} (S : Matrix n n) (u : Carrier) (v : Fin n → Carrier) (i : Fin n) →
  coefficient S u v i ≈ sum {n} (λ j → v j * (u * adj S j i))
coefficient-adj {n} S u v i = trans (*-congˡ (row-linear (tabulate S) i v))
  (trans (*-distribˡ-sum {n} u (λ j → v j * adj S j i)) (sum-cong-≋ {n} (λ j → sym (swap (v j) (adj S j i)))))
  where
  swap : ∀ a b → a * (u * b) ≈ u * (a * b)
  swap a b = trans (sym (*-assoc a u b)) (trans (*-cong (*-comm a u) refl) (*-assoc u a b))

-- Selection matrices: (sel-rows p · A) = A[p,:], (A · sel-cols q) = A[:,q].
sel-rows : ∀ {m r} → Vec (Fin m) r → Matrix r m
sel-rows p = rowsAt (lookup p)

sel-cols : ∀ {n r} → Vec (Fin n) r → Matrix n r
sel-cols q = colsAt (lookup q)

-- Two-sided certificate L·A·R = I_r and R′·… : L = rows p, R = columns q followed by the inverse u·adj S of the minor.
certificate : ∀ {m n r} (A : Matrix m n) (p : Vec (Fin m) r) (q : Vec (Fin n) r) {u} →
  det (minor A p q) * u ≈ 1# →
  let B = λ a b → u * adj (minor A p q) a b in
  ((sel-rows p · A) · (sel-cols q · B) ≋ I) × (B · ((sel-rows p · A) · sel-cols q) ≋ I)
certificate {r = r} A p q {u} du = ≋-trans (≋-sym (·-assoc LA Cs B)) (≋-trans (·-cong LAC≋S ≋-refl) SB)
  , ≋-trans (·-cong ≋-refl LAC≋S) BS
  where
  S = minor A p q
  B = λ a b → u * adj S a b
  LA = sel-rows p · A
  Cs = sel-cols q
  LAC≋S : (LA · Cs) ≋ S
  LAC≋S = select (lookup p) A (lookup q)
  SB : (S · B) ≋ I
  SB = proj₂ (det-unit-inverse S u du)
  BS : (B · S) ≋ I
  BS = left-inverse S B du SB
