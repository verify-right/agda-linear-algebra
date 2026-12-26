{-# OPTIONS --safe --without-K #-}
-- Multilinear functions of the rows of a matrix, and the universal property
-- of the determinant.
--
-- `Multilinear Φ`: in every position, Φ(…, r, …) = Σ_a r(a)·Φ(…, e_a, …).
--   * `ml-respects`: Φ respects pointwise equality of rows.
--   * `expansion-times`: Φ(AB) = Σ_τ term(A, τ)·Φ(B_τ), where B_τ has the rows
--     B_{τ₁}, …, B_{τ_d}; `expansion` is the case B = I, so Φ is determined by
--     its values on unit rows.
--   * `alternating-times`: if G is also alternating and A is square, then
--       G(AB) = det(A)·G(B),
--     because G(B_τ) = ε(τ)·G(B) (`Matrix.Determinant.Sign.square-alternating`).
--   * `alternating-unique`: the case B = I, G(A) = det(A)·G(I). Hence det is
--     the only alternating multilinear function with value 1 at I.
--   * `det-top`, `det-bottom`: the same for some of the rows only,
--       det [ PB ; Y ] = det(P)·det [ B ; Y ],   det [ X ; QB ] = det(Q)·det [ X ; B ].
-- Multilinear functions are closed under pointwise ≈, scaling, finite sums and
-- fixing the last or first rows (`ml-…`); `D-multilinear` follows.
-- Reference: S. Lang, Algebra, revised 3rd ed., Springer GTM 211, 2002,
--   Chapter XIII, §4, Proposition 4.10 (uniqueness of alternating forms);
--   Mathlib, Mathlib/LinearAlgebra/Determinant.lean,
--   `AlternatingMap.eq_smul_basis_det`.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.Multilinear {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Level
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; lookup; tabulate; allFin)
open import Data.Vec.Properties using (tabulate-allFin; tabulate-∘; lookup∘tabulate; lookup-map; lookup-++ˡ; lookup-++ʳ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Alternating R using (Alternating; alt-map; alt-prefix; alt-suffix)
open import Matrix.Base semiring using (Matrix; I; _·_; delta-right)
open import Matrix.BlockCat semiring using (vcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ)
open import Matrix.Determinant.Sign R using (ε; square-alternating)
open import Matrix.Determinant.Base R
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

private
  variable k m : ℕ

Multilinear : ∀ {d} → (Vec (Row k) d → Carrier) → Set (c Level.⊔ ℓ)
Multilinear {d = zero} Φ = ⊤
Multilinear {k = k} {d = suc d} Φ = (∀ r rs → Φ (r ∷ rs) ≈ sum (λ a → r a * Φ (I a ∷ rs))) × (∀ r → Multilinear (λ rs → Φ (r ∷ rs)))

------------------------------------------------------------------------
-- Closure

ml-cong : ∀ {d} {Φ Ψ : Vec (Row k) d → Carrier} → (∀ rs → Φ rs ≈ Ψ rs) → Multilinear Φ → Multilinear Ψ
ml-cong {d = zero} e _ = tt
ml-cong {k = k} {d = suc d} e (head , rest) =
  (λ r rs → trans (sym (e _)) (trans (head r rs) (sum-cong-≋ {k} (λ a → *-congˡ (e _)))))
  , λ r → ml-cong (λ rs → e (r ∷ rs)) (rest r)

ml-scale : ∀ {d} x {Φ : Vec (Row k) d → Carrier} → Multilinear Φ → Multilinear (λ rs → x * Φ rs)
ml-scale {d = zero} x _ = tt
ml-scale {k = k} {d = suc d} x (head , rest) =
  (λ r rs → trans (*-congˡ (head r rs)) (trans (*-distribˡ-sum {k} x _)
     (sum-cong-≋ {k} (λ a → solve 3 (λ x p q → x :* (p :* q) := p :* (x :* q)) refl x _ _))))
  , λ r → ml-scale x (rest r)

ml-zero : ∀ {d} → Multilinear {k = k} {d = d} (λ _ → 0#)
ml-zero {d = zero} = tt
ml-zero {k = k} {d = suc d} = (λ r rs → sym (trans (sum-cong-≋ {k} (λ a → zeroʳ (r a))) (zero-sum k))) , λ r → ml-zero
  where
  zero-sum : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  zero-sum zero = refl
  zero-sum (suc n) = trans (+-identityˡ _) (zero-sum n)

ml-+ : ∀ {d} {Φ Ψ : Vec (Row k) d → Carrier} → Multilinear Φ → Multilinear Ψ → Multilinear (λ rs → Φ rs + Ψ rs)
ml-+ {d = zero} _ _ = tt
ml-+ {k = k} {d = suc d} (hΦ , rΦ) (hΨ , rΨ) =
  (λ r rs → trans (+-cong (hΦ r rs) (hΨ r rs)) (trans (sym (∑-distrib-+ {k} _ _)) (sum-cong-≋ {k} (λ a → sym (distribˡ (r a) _ _)))))
  , λ r → ml-+ (rΦ r) (rΨ r)

ml-sum : ∀ {d n} (Φ : Fin n → Vec (Row k) d → Carrier) → (∀ i → Multilinear (Φ i)) → Multilinear (λ rs → sum (λ i → Φ i rs))
ml-sum {n = zero} Φ h = ml-zero
ml-sum {n = suc n} Φ h = ml-+ (h Fin.zero) (ml-sum (λ i → Φ (Fin.suc i)) (λ i → h (Fin.suc i)))

ml-box : ∀ {d e} (Φ : Vec (Fin m) e → Vec (Row k) d → Carrier) → (∀ S → Multilinear (Φ S)) →
  Multilinear (λ rs → box (λ S → Φ S rs))
ml-box {e = zero} Φ h = h []
ml-box {e = suc e} Φ h = ml-sum (λ a rs → box (λ S → Φ (a ∷ S) rs)) (λ a → ml-box (λ S → Φ (a ∷ S)) (λ S → h (a ∷ S)))

term-multilinear : ∀ {d} (τ : Vec (Fin k) d) → Multilinear (λ rs → term rs τ)
term-multilinear [] = tt
term-multilinear {k = k} (b ∷ τ) =
  (λ r rs → sym (trans (sum-cong-≋ {k} (λ a → sym (*-assoc (r a) (I a b) _))) (trans (sym (*-distribʳ-sum {k} _ (λ a → r a * I a b)))
               (*-congʳ (delta-right b r)))))
  , λ r → ml-scale (r b) (term-multilinear τ)

-- D is multilinear in its rows.
D-multilinear : ∀ {d} → Multilinear {k = k} {d = d} D
D-multilinear {k = k} {d = d} = ml-box {m = k} (λ σ rs → ε σ * term rs σ) (λ σ → ml-scale (ε σ) (term-multilinear σ))

-- Fixing the last rows, or the first rows.
ml-prefix : ∀ {d e} {Φ : Vec (Row k) (d ℕ.+ e) → Carrier} → Multilinear Φ → ∀ w → Multilinear {d = d} (λ v → Φ (v ++ w))
ml-prefix {d = zero} _ w = tt
ml-prefix {d = suc d} (head , rest) w = (λ r rs → head r (rs ++ w)) , λ r → ml-prefix {d = d} (rest r) w

ml-suffix : ∀ {d e} {Φ : Vec (Row k) (d ℕ.+ e) → Carrier} → Multilinear Φ → (v : Vec (Row k) d) → Multilinear {d = e} (λ w → Φ (v ++ w))
ml-suffix ml [] = ml
ml-suffix (_ , rest) (r ∷ v) = ml-suffix (rest r) v

------------------------------------------------------------------------
-- Values on products and on unit rows

ml-respects : ∀ {d} {Φ : Vec (Row k) d → Carrier} → Multilinear Φ → ∀ u v → (∀ i l → lookup u i l ≈ lookup v i l) → Φ u ≈ Φ v
ml-respects _ [] [] _ = refl
ml-respects {k = k} {Φ = Φ} (head , rest) (r ∷ u) (s ∷ v) e = begin
  Φ (r ∷ u)                       ≈⟨ ml-respects (rest r) u v (λ i → e (Fin.suc i)) ⟩
  Φ (r ∷ v)                       ≈⟨ head r v ⟩
  sum (λ a → r a * Φ (I a ∷ v))   ≈⟨ sum-cong-≋ {k} (λ a → *-congʳ (e Fin.zero a)) ⟩
  sum (λ a → s a * Φ (I a ∷ v))   ≈⟨ head s v ⟨
  Φ (s ∷ v)                       ∎

-- Φ(AB) = Σ_τ term(A, τ)·Φ(B_τ), for A (d × k) and B (k × m).
expansion-times : ∀ {d} {Φ : Vec (Row m) d → Carrier} → Multilinear Φ → ∀ rs (B : Fin k → Row m) →
  Φ (rows-times rs B) ≈ box (λ τ → term rs τ * Φ (map B τ))
expansion-times _ [] B = sym (*-identityˡ _)
expansion-times {m = m} {k = k} {d = suc d} {Φ} (head , rest) (r ∷ rs) B = begin
  Φ ((λ j → sum (λ l → r l * B l j)) ∷ rs′)
    ≈⟨ head _ rs′ ⟩
  sum (λ j → sum (λ l → r l * B l j) * Φ (I j ∷ rs′))
    ≈⟨ sum-cong-≋ {m} (λ j → trans (*-distribʳ-sum {k} _ (λ l → r l * B l j)) (sum-cong-≋ {k} (λ l → *-assoc _ _ _))) ⟩
  sum (λ j → sum (λ l → r l * (B l j * Φ (I j ∷ rs′))))
    ≈⟨ ∑-comm {m} {k} (λ j l → r l * (B l j * Φ (I j ∷ rs′))) ⟩
  sum (λ l → sum (λ j → r l * (B l j * Φ (I j ∷ rs′))))
    ≈⟨ sum-cong-≋ {k} (λ l → trans (sym (*-distribˡ-sum {m} (r l) _)) (*-congˡ (sym (head (B l) rs′)))) ⟩
  sum (λ l → r l * Φ (B l ∷ rs′))
    ≈⟨ sum-cong-≋ {k} (λ l → *-congˡ (expansion-times (rest (B l)) rs B)) ⟩
  sum (λ l → r l * box (λ τ → term rs τ * Φ (B l ∷ map B τ)))
    ≈⟨ sum-cong-≋ {k} (λ l → trans (sym (box-scale {d = d} (r l) _)) (box-cong {d = d} (λ τ → sym (*-assoc _ _ _)))) ⟩
  sum (λ l → box (λ τ → (r l * term rs τ) * Φ (B l ∷ map B τ))) ∎
  where rs′ = rows-times rs B

expansion : ∀ {d} {Φ : Vec (Row k) d → Carrier} → Multilinear Φ → ∀ rs → Φ rs ≈ box (λ σ → term rs σ * Φ (map I σ))
expansion ml rs = trans (ml-respects ml rs (rows-times rs I) (λ i l →
    trans (sym (delta-right l (lookup rs i))) (reflexive (P.cong (λ r → r l) (P.sym (lookup-map i times-I rs))))))
  (expansion-times ml rs I)
  where
  times-I : Row _ → Row _
  times-I r j = sum (λ l → r l * I l j)

------------------------------------------------------------------------
-- The universal property of the determinant

-- G(AB) = det(A)·G(B), for A (n × n) and B (n × m).
alternating-times : ∀ {n} {G : Vec (Row m) n → Carrier} → Alternating G → Multilinear G →
  (A : Matrix n n) (B : Matrix n m) → G (tabulate (A · B)) ≈ det A * G (tabulate B)
alternating-times {n = n} {G} alt ml A B = begin
  G (tabulate (A · B))
    ≡⟨ P.cong G (tabulate-∘ (λ r j → sum (λ l → r l * B l j)) A) ⟩
  G (rows-times (tabulate A) B)
    ≈⟨ expansion-times ml (tabulate A) B ⟩
  box (λ τ → term (tabulate A) τ * G (map B τ))
    ≈⟨ box-cong {d = n} (λ τ → trans (*-congˡ (square-alternating (alt-map B alt) τ))
         (solve 3 (λ t e x → t :* (e :* x) := x :* (e :* t)) refl (term (tabulate A) τ) (ε τ) (G (map B (allFin n))))) ⟩
  box (λ τ → G (map B (allFin n)) * (ε τ * term (tabulate A) τ))
    ≈⟨ box-scale {d = n} (G (map B (allFin n))) (λ τ → ε τ * term (tabulate A) τ) ⟩
  G (map B (allFin n)) * det A
    ≈⟨ trans (*-comm _ _) (*-congˡ (reflexive (P.cong G (P.sym (tabulate-allFin B))))) ⟩
  det A * G (tabulate B) ∎

private
  tabulate-respects : ∀ {n} {G : Vec (Row m) n → Carrier} → Multilinear G → {A B : Matrix n m} →
    (∀ i j → A i j ≈ B i j) → G (tabulate A) ≈ G (tabulate B)
  tabulate-respects ml {A} {B} e = ml-respects ml _ _ (λ i l →
    trans (reflexive (P.cong (λ r → r l) (lookup∘tabulate A i)))
      (trans (e i l) (reflexive (P.cong (λ r → r l) (P.sym (lookup∘tabulate B i))))))

-- G(A) = det(A)·G(I).
alternating-unique : ∀ {n} {G : Vec (Row n) n → Carrier} → Alternating G → Multilinear G →
  (A : Matrix n n) → G (tabulate A) ≈ det A * G (tabulate I)
alternating-unique alt ml A =
  trans (tabulate-respects ml (λ i j → sym (delta-right j (A i)))) (alternating-times alt ml A I)

------------------------------------------------------------------------
-- Some of the rows

private
  -- The rows of [ X ; Y ].
  det-vcat : ∀ {p q} (X : Matrix p (p ℕ.+ q)) (Y : Matrix q (p ℕ.+ q)) → det (vcat X Y) ≈ D (tabulate X ++ tabulate Y)
  det-vcat {p} {q} X Y = ml-respects D-multilinear (tabulate (vcat X Y)) (tabulate X ++ tabulate Y)
      (λ i l → trans (reflexive (P.cong (λ r → r l) (lookup∘tabulate (vcat X Y) i))) (rows i l))
    where
    rows : ∀ i l → vcat X Y i l ≈ lookup (tabulate X ++ tabulate Y) i l
    rows = fin-cases p q _
      (λ a l → reflexive (P.trans (vcat-↑ˡ X Y a l) (P.sym (P.cong (λ r → r l)
        (P.trans (lookup-++ˡ (tabulate X) (tabulate Y) a) (lookup∘tabulate X a))))))
      (λ b l → reflexive (P.trans (vcat-↑ʳ X Y b l) (P.sym (P.cong (λ r → r l)
        (P.trans (lookup-++ʳ (tabulate X) (tabulate Y) b) (lookup∘tabulate Y b))))))

module _ {p q} where
  det-top : (P : Matrix p p) (B : Matrix p (p ℕ.+ q)) (Y : Matrix q (p ℕ.+ q)) →
    det (vcat (P · B) Y) ≈ det P * det (vcat B Y)
  det-top P B Y = trans (det-vcat (P · B) Y) (trans
    (alternating-times (alt-prefix (D-alternating (p ℕ.+ q)) (tabulate Y)) (ml-prefix D-multilinear (tabulate Y)) P B)
    (*-congˡ (sym (det-vcat B Y))))

  det-bottom : (X : Matrix p (p ℕ.+ q)) (Q : Matrix q q) (B : Matrix q (p ℕ.+ q)) →
    det (vcat X (Q · B)) ≈ det Q * det (vcat X B)
  det-bottom X Q B = trans (det-vcat X (Q · B)) (trans
    (alternating-times (alt-suffix (D-alternating (p ℕ.+ q)) (tabulate X)) (ml-suffix D-multilinear (tabulate X)) Q B)
    (*-congˡ (sym (det-vcat X B))))
