{-# OPTIONS --safe --without-K #-}
-- Divisibility of minors of a perturbed matrix of bounded rank.
--
-- Let R be a commutative ring and q ∈ R. Let T = J·F + q·B, where J is n × r, F is r × n, B is n × n and n = r + j.
-- Then q^j divides det T (`minor-divisible`). A rank-r matrix A = J·F is perturbed by a matrix divisible by q,
-- and every minor of size r + j picks up j factors of q.
-- Proof: T = [J | B]·[F ; q·I], an n × (r+n) matrix times an (r+n) × n matrix. By Cauchy–Binet
-- (`rows`, below) it is enough to show q^j ∣ det of the n rows of [F ; q·I] selected by an increasing word s.
-- Those rows are the rows of [F ; I] scaled by c(s) = 1 on the first r indices and q on the others, so the minor
-- is det(diag c(s_a)) · det([F ; I]_s) (`det-det`). An increasing word has s_a ≥ a, so c(s_a) = q for the j indices a ≥ r.
-- Reference: the integer case is the divisibility step of Liouville's inequality for matrices; it is used, for example,
--   in the proof of Theorem 1 of T. Eto, "Reading OpenAI's proof of the extended Riemann hypothesis" (head of
--   `New/Model/Geodesic/Main.lean` in the formalization it discusses). Cauchy–Binet: F. R. Gantmacher, The Theory of
--   Matrices, Vol. 1, Ch. I, §2.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.MinorDivisibility {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero; _+_)
open CommutativeRing R using () renaming (_+_ to _⊕_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using ([_,_]′)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup)
open import Data.Vec.Properties using (tabulate-∘; tabulate∘lookup)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Function.Base using (_∘_)
open import Algebra.SmithShape R using (_∥_; ∥-refl; ∥-cong; ∥-zero; ∥-sum; ∥-mulʳ; ∥-mulˡ)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; delta-left; delta-right)
open import Matrix.BlockCat semiring using (vcat; hcat; hcat-vcat; vcat-↑ˡ; vcat-↑ʳ; fin-cases)
open import Matrix.Addition semiring using (_⊞_)
open import Matrix.Determinant R using (det; term; D; box; det-cong; det-mul)
open import Matrix.Determinant.Sign R using (Increasing; increasing?)
open import Matrix.Determinant.Triangular R using (prod; prod-cong; upper)
open import Matrix.CauchyBinet R using (cauchy-binet; restrict; increasing-weight; I-diag; I-off)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

------------------------------------------------------------------------
-- Divisibility lemmas

private
  ∥-mul : ∀ {a b x y} → a ∥ x → b ∥ y → (a * b) ∥ (x * y)
  ∥-mul {a} {b} {x} {y} (p , e) (q , f) = p * q , trans (*-cong e f)
    (solve 4 (λ a p b q → (a :* p) :* (b :* q) := (a :* b) :* (p :* q)) refl a p b q)

  box-div : ∀ {m n} h (f : Vec (Fin m) n → Carrier) → (∀ v → h ∥ f v) → h ∥ box f
  box-div {n = zero} h f e = e []
  box-div {n = suc n} h f e = ∥-sum h _ λ i → box-div h (λ v → f (i ∷ v)) (λ v → e (i ∷ v))

-- If a divisor divides the minor on every increasing selection of rows of B, it divides det (L · B).
-- Only the increasing selections occur in the Cauchy–Binet sum.
rows : ∀ {m k} e (L : Matrix k m) (B : Matrix m k) →
  (∀ (v : Vec (Fin m) k) → Increasing 0 v → e ∥ det (λ a b → B (lookup v a) b)) → e ∥ det (L · B)
rows {m} {k} e L B hh = ∥-cong (sym expansion) (box-div e f each)
  where
  f : Vec (Fin m) k → Carrier
  f v = increasing-weight v * (D (map B v) * D (map (restrict v) (Data.Vec.Base.tabulate L)))
  expansion : det (L · B) ≈ box f
  expansion = trans (reflexive (P.cong D (tabulate-∘ (λ rw j → sum (λ l → rw l * B l j)) L)))
    (cauchy-binet (Data.Vec.Base.tabulate L) B)
  each : ∀ v → e ∥ f v
  each v with increasing? 0 v
  ... | no _ = ∥-cong (sym (zeroˡ _)) ∥-zero
  ... | yes inc = ∥-cong (sym (*-identityˡ _)) (∥-mulʳ _
        (∥-cong (reflexive (P.cong D (P.trans (tabulate-∘ B (lookup v)) (P.cong (map B) (tabulate∘lookup v)))))
          (hh v inc)))

-- q^j.
pow : Carrier → ℕ → Carrier
pow q zero = 1#
pow q (suc j) = q * pow q j

-- If q divides every factor from position r on, then q^j divides a product of r + j factors.
prod-div : ∀ q r j (g : Fin (r + j) → Carrier) → (∀ a → r ≤ toℕ a → q ∥ g a) → pow q j ∥ prod g
prod-div q zero zero g h = 1# , sym (*-identityʳ 1#)
prod-div q zero (suc j) g h = ∥-mul (h Fin.zero z≤n) (prod-div q zero j (g ∘ Fin.suc) (λ a _ → h (Fin.suc a) z≤n))
prod-div q (suc r) j g h = ∥-mulˡ (g Fin.zero) (prod-div q r j (g ∘ Fin.suc) (λ a le → h (Fin.suc a) (s≤s le)))

-- Entries of an increasing word: ℓ + i ≤ vᵢ.
increasing-ge : ∀ {m d} ℓ (v : Vec (Fin m) d) → Increasing ℓ v → ∀ i → ℓ + toℕ i ≤ toℕ (lookup v i)
increasing-ge ℓ (a ∷ v) (ℓ≤a , inc) Fin.zero = P.subst (_≤ toℕ a) (P.sym (NP.+-identityʳ ℓ)) ℓ≤a
increasing-ge ℓ (a ∷ v) (ℓ≤a , inc) (Fin.suc i) = NP.≤-trans
  (NP.≤-reflexive (NP.+-suc ℓ (toℕ i)))
  (NP.≤-trans (s≤s (NP.+-monoˡ-≤ (toℕ i) ℓ≤a)) (increasing-ge (suc (toℕ a)) v inc i))

------------------------------------------------------------------------
-- The rows [F ; q·I] selected by an increasing word

module _ (q : Carrier) (r n : ℕ) (F : Matrix r n) where

  -- The scalar 1 on the first r indices and q on the others.
  scale : Fin (r + n) → Carrier
  scale s = [ (λ _ → 1#) , (λ _ → q) ]′ (splitAt r s)

  scale-high : ∀ s → r ≤ toℕ s → scale s P.≡ q
  scale-high s le = P.cong [ (λ _ → 1#) , (λ _ → q) ]′ (FP.splitAt-≥ r s le)

  scale-low : ∀ i → scale (i ↑ˡ n) P.≡ 1#
  scale-low i = P.cong [ (λ _ → 1#) , (λ _ → q) ]′ (FP.splitAt-↑ˡ r i n)

  scale-top : ∀ i → scale (r ↑ʳ i) P.≡ q
  scale-top i = P.cong [ (λ _ → 1#) , (λ _ → q) ]′ (FP.splitAt-↑ʳ r n i)

  -- [F ; q·I] and [F ; I].
  Q Q′ : Matrix (r + n) n
  Q = vcat F (λ a b → q * I a b)
  Q′ = vcat F I

  Q-scale : ∀ s b → Q s b ≈ scale s * Q′ s b
  Q-scale = fin-cases r n (λ s → ∀ b → Q s b ≈ scale s * Q′ s b)
    (λ i b → trans (reflexive (vcat-↑ˡ F (λ a b → q * I a b) i b))
      (trans (sym (*-identityˡ _)) (trans (*-congʳ (sym (reflexive (scale-low i)))) (*-congˡ (reflexive (P.sym (vcat-↑ˡ F I i b)))))))
    (λ i b → trans (reflexive (vcat-↑ʳ F (λ a b → q * I a b) i b))
      (trans (*-congʳ (reflexive (P.sym (scale-top i)))) (*-congˡ (reflexive (P.sym (vcat-↑ʳ F I i b))))))

-- The minor of [F ; q·I] on an increasing selection of rows is divisible by q^j.
selected-minor : ∀ q r j (F : Matrix r (r + j)) (v : Vec (Fin (r + (r + j))) (r + j)) → Increasing 0 v →
  pow q j ∥ det (λ a b → Q q r (r + j) F (lookup v a) b)
selected-minor q r j F v inc = ∥-cong (sym (trans (det-cong factor) (det-mul Δ Qv))) (∥-mulʳ (det Qv) div)
  where
  n = r + j
  sc : Fin n → Carrier
  sc a = scale q r n F (lookup v a)
  Δ Qv : Matrix n n
  Δ a l = I a l * sc l
  Qv a b = Q′ q r n F (lookup v a) b

  factor : (λ a b → Q q r n F (lookup v a) b) ≋ (Δ · Qv)
  factor a b = begin
    Q q r n F (lookup v a) b                      ≈⟨ Q-scale q r n F (lookup v a) b ⟩
    sc a * Qv a b                                  ≈⟨ sym (delta-left a (λ l → sc l * Qv l b)) ⟩
    sum (λ l → I a l * (sc l * Qv l b))            ≈⟨ sum-cong-≋ (λ l → sym (*-assoc (I a l) (sc l) (Qv l b))) ⟩
    sum (λ l → (I a l * sc l) * Qv l b)            ∎

  below : ∀ i l → Fin._<_ l i → Δ i l ≈ 0#
  below i l l<i = trans (*-congʳ (I-off (λ eq → FP.<⇒≢ l<i (P.sym eq)))) (zeroˡ _)

  diagonal : det Δ ≈ prod sc
  diagonal = trans (upper Δ below) (prod-cong {f = λ i → Δ i i} {g = sc} (λ i → trans (*-congʳ (I-diag i)) (*-identityˡ (sc i))))

  scaled : ∀ a → r ≤ toℕ a → q ∥ sc a
  scaled a le = ∥-cong {q} (reflexive (P.sym (scale-high q r n F (lookup v a) (NP.≤-trans le (increasing-ge 0 v inc a))))) (∥-refl {q})

  div : pow q j ∥ det Δ
  div = ∥-cong (sym diagonal) (prod-div q r j sc scaled)

------------------------------------------------------------------------
-- Main result

-- If T = J·F + q·B with J : n × r, F : r × n, B : n × n and n = r + j, then q^j ∣ det T.
minor-divisible : ∀ q r j (J : Matrix (r + j) r) (F : Matrix r (r + j)) (B T : Matrix (r + j) (r + j)) →
  (∀ a b → T a b ≈ (J · F) a b ⊕ q * B a b) → pow q j ∥ det T
minor-divisible q r j J F B T eq = ∥-cong (sym (det-cong T≋PQ)) (rows (pow q j) (hcat J B) (Q q r n F) (selected-minor q r j F))
  where
  n = r + j
  G : Matrix n n
  G a b = q * I a b

  scale-B : ∀ a b → (B · G) a b ≈ q * B a b
  scale-B a b = trans (sum-cong-≋ (λ l → solve 3 (λ x y z → x :* (y :* z) := (y :* x) :* z) refl (B a l) q (I l b)))
    (delta-right b (λ l → q * B a l))

  T≋PQ : T ≋ (hcat J B · Q q r n F)
  T≋PQ a b = trans (eq a b) (sym (trans (hcat-vcat J B F G a b) (+-cong refl (scale-B a b))))
