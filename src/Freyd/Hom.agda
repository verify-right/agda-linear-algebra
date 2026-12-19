{-# OPTIONS --safe --without-K #-}
-- The Hom object of two finitely presented modules, as a presentation
-- (Posur, "A constructive approach to Freyd categories", arXiv:1712.03492v1, Construction 6.13, in the concrete case
-- where the homomorphism structure is the Kronecker product, his Example 6.5).
--
-- A map A → B is a matrix X : gen A × gen B with ρA·X = W·ρB for some W, taken modulo X ↦ X + H·ρB. Vectorizing
-- (`Matrix.VecSystem`), each operation becomes a right multiplication by a Kronecker matrix:
--     Φ = (I ⊗ ρA)ᵀ   sends vec X to vec (ρA·X)      — the left side of the respecting condition
--     Ψ = (ρBᵀ ⊗ I)ᵀ  sends vec W to vec (W·ρB)      — its right side
--     Θ = (ρBᵀ ⊗ I)ᵀ  sends vec H to vec (H·ρB)      — the maps that vanish in the quotient
-- so the Hom object is the preimage of the row space of Ψ under Φ, modulo the row space of Θ:
--     generators   the rows of `Freyd.RowIntersection.Pullback.preimage` for Φ and Ψ;
--     relations    `rows` = the Θ-image written in those generators, stacked with their syzygies.
-- The Θ-image lies in the preimage because ρA·(H·ρB) = (ρA·H)·ρB, which in Kronecker form is `assoc-law`,
-- `Θ · Φ ≋ Ξ · Ψ`, proved from the mixed product law; the syzygies come from the same weak kernel.
--
-- Proved here: `hom` is a presentation; every map gives an element whose image under the generators is its datum
-- (`element`, `element-datum`); every element gives a map (`fromRow`); and the datum round-trips
-- (`fromRow-element`). Not proved: injectivity modulo the relations, which needs uniqueness of the factorization
-- through `preimage` — the weak kernel supplies existence only. `Freyd.HomExample` computes Hom(ℤ/2, ℤ/4).
open import Algebra.Bundles using (CommutativeRing)
module Freyd.Hom {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; semiring; commutativeSemiring; refl; sym; trans)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ; ∃; _,_; _×_; proj₁; proj₂)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; _ᵀ; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; mixed-product; ⊗-cong)
open import Matrix.VecSystem commutativeSemiring using (vecR; kron-row; vec-cong; vec-reflects; ·-transpose)
open import Matrix.KroneckerVec commutativeSemiring using (vec; unvec; unvec-vec; vec-unvec)
open import Freyd.Presentation semiring using (Obj; obj; Map; map)
open import Freyd.Cokernel semiring using (stack)
open import Freyd.Kernel R using (WeakKernel)
open import Freyd.RowIntersection R using (module Pullback)
open Obj
open Map

private
  -- The identity matrix is symmetric; `Matrix.Base` does not say so.
  I-sym : ∀ {m} (i j : Fin m) → I i j ≈ I j i
  I-sym zero zero = refl
  I-sym zero (suc j) = refl
  I-sym (suc i) zero = refl
  I-sym (suc i) (suc j) = I-sym i j

  Iᵀ≋I : ∀ {m} → ((I {m}) ᵀ) ≋ I
  Iᵀ≋I i j = I-sym j i

  vecR-cong : ∀ {m n} {X Y : Matrix m n} → X ≋ Y → vecR X ≋ vecR Y
  vecR-cong e _ j = vec-cong e j

  vecR-reflects : ∀ {m n} {X Y : Matrix m n} → vecR X ≋ vecR Y → X ≋ Y
  vecR-reflects e = vec-reflects (λ j → e zero j)

module _ (WK : WeakKernel) (A B : Obj) where
  open WeakKernel WK

  private
    gA = gen A
    rA = rel A
    gB = gen B
    rB = rel B

  Φ : Matrix (gB ℕ.* gA) (gB ℕ.* rA)
  Φ = ((I {gB}) ⊗ ρ A) ᵀ

  Ψ : Matrix (rB ℕ.* rA) (gB ℕ.* rA)
  Ψ = (((ρ B) ᵀ) ⊗ (I {rA})) ᵀ

  Θ : Matrix (rB ℕ.* gA) (gB ℕ.* gA)
  Θ = (((ρ B) ᵀ) ⊗ (I {gA})) ᵀ

  private
    Ξ : Matrix (rB ℕ.* gA) (rB ℕ.* rA)
    Ξ = ((I {rB}) ⊗ ρ A) ᵀ

    -- ρA·(H·ρB) = (ρA·H)·ρB, in Kronecker form: both sides are (ρBᵀ ⊗ ρA)ᵀ.
    target : Matrix (rB ℕ.* gA) (gB ℕ.* rA)
    target = ((((ρ B) ᵀ) ⊗ (ρ A)) ᵀ)

    left-side : (Θ · Φ) ≋ target
    left-side = ≋-trans (≋-sym (·-transpose ((I {gB}) ⊗ ρ A) (((ρ B) ᵀ) ⊗ (I {gA}))))
      (λ i j → trans (mixed-product (I {gB}) (ρ A) ((ρ B) ᵀ) (I {gA}) j i)
                     (⊗-cong (·-identityˡ ((ρ B) ᵀ)) (·-identityʳ (ρ A)) j i))

    right-side : (Ξ · Ψ) ≋ target
    right-side = ≋-trans (≋-sym (·-transpose (((ρ B) ᵀ) ⊗ (I {rA})) ((I {rB}) ⊗ ρ A)))
      (λ i j → trans (mixed-product ((ρ B) ᵀ) (I {rA}) (I {rB}) (ρ A) j i)
                     (⊗-cong (·-identityʳ ((ρ B) ᵀ)) (·-identityˡ (ρ A)) j i))

    assoc-law : (Θ · Φ) ≋ (Ξ · Ψ)
    assoc-law = ≋-trans left-side (≋-sym right-side)

  module P = Pullback WK Φ Ψ

  private
    inside : ∃ λ (L : Matrix (rB ℕ.* gA) P.generators) → ((L · P.preimage) ≋ Θ) × ((L · P.rightCoefficients) ≋ Ξ)
    inside = P.factor Θ Ξ assoc-law

    syzygies = proj₁ (ker P.preimage)

    Syz : Matrix syzygies P.generators
    Syz = proj₂ (ker P.preimage)

  rows : Matrix ((rB ℕ.* gA) ℕ.+ syzygies) P.generators
  rows = stack (proj₁ inside) Syz

  hom : Obj
  hom = obj P.generators ((rB ℕ.* gA) ℕ.+ syzygies) rows

  ------------------------------------------------------------------------
  -- A map gives an element.

  private
    respects-vec : ∀ (f : Map A B) → ((vecR (datum f)) · Φ) ≋ ((vecR (witness f)) · Ψ)
    respects-vec f = ≋-trans (kron-row (ρ A) (datum f) (I {gB}))
      (≋-trans (vecR-cong shift) (≋-sym (kron-row (I {rA}) (witness f) ((ρ B) ᵀ))))
      where
      shift : ((ρ A · datum f) · ((I {gB}) ᵀ)) ≋ ((I {rA} · witness f) · ρ B)
      shift = ≋-trans (·-cong {A = ρ A · datum f} ≋-refl Iᵀ≋I)
        (≋-trans (·-identityʳ (ρ A · datum f))
        (≋-trans (respects f) (≋-sym (·-cong (·-identityˡ (witness f)) ≋-refl))))

    witnessed : ∀ (f : Map A B) →
      ∃ λ (x : Matrix 1 P.generators) → ((x · P.preimage) ≋ vecR (datum f)) × ((x · P.rightCoefficients) ≋ vecR (witness f))
    witnessed f = P.factor (vecR (datum f)) (vecR (witness f)) (respects-vec f)

  element : (f : Map A B) → Matrix 1 P.generators
  element f = proj₁ (witnessed f)

  element-datum : ∀ (f : Map A B) → ((element f) · P.preimage) ≋ vecR (datum f)
  element-datum f = proj₁ (proj₂ (witnessed f))

  ------------------------------------------------------------------------
  -- An element gives a map.

  fromRow : Matrix 1 P.generators → Map A B
  fromRow x = map X W respects′
    where
    X : Matrix gA gB
    X = unvec {gA} {gB} (λ k → (x · P.preimage) zero k)
    W : Matrix rA rB
    W = unvec {rA} {rB} (λ k → (x · P.rightCoefficients) zero k)
    row-X : (vecR X) ≋ (x · P.preimage)
    row-X zero k = vec-unvec {gA} {gB} (λ l → (x · P.preimage) zero l) k
    row-W : (vecR W) ≋ (x · P.rightCoefficients)
    row-W zero k = vec-unvec {rA} {rB} (λ l → (x · P.rightCoefficients) zero l) k
    vecs : (vecR ((ρ A · X) · ((I {gB}) ᵀ))) ≋ (vecR ((I {rA} · W) · ρ B))
    vecs = ≋-trans (≋-sym (kron-row (ρ A) X (I {gB})))
      (≋-trans (·-cong row-X ≋-refl)
      (≋-trans (P.preimage-sound x)
      (≋-trans (·-cong (≋-sym row-W) ≋-refl) (kron-row (I {rA}) W ((ρ B) ᵀ)))))
    respects′ : (ρ A · X) ≋ (W · ρ B)
    respects′ = ≋-trans (≋-sym (≋-trans (·-cong {A = ρ A · X} ≋-refl Iᵀ≋I) (·-identityʳ (ρ A · X))))
      (≋-trans (vecR-reflects vecs) (·-cong (·-identityˡ W) ≋-refl))

  -- The datum round-trips.
  fromRow-element : ∀ (f : Map A B) → datum (fromRow (element f)) ≋ datum f
  fromRow-element f = ≋-trans (λ i j → unvec-vec-at i j) (unvec-vec (datum f))
    where
    unvec-vec-at : ∀ i j → unvec {gA} {gB} (λ k → ((element f) · P.preimage) zero k) i j ≈
                           unvec {gA} {gB} (vec (datum f)) i j
    unvec-vec-at i j = element-datum f zero _
