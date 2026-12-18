# Finite linear constraints and observations

Fields are finite (`Fin q`) unless stated otherwise. `LinearAlgebra.FiniteFieldTransport` turns any field with a bijection to `Fin q` into one on `Fin q`.

## Dependencies

```
Elimination ─┬─ KernelBasis ─── KernelFactor
             ├─ Factorization ─── PresentationEquality ─── ReducedEchelon.Existence
             └─ AffineSolve ─┬─ SolutionCount ─── FiniteFieldTransport
                             ├─ ConditionalAffine ─── ConditionalFibre
                             └─ HidingCertificate ─── AffineView, KernelBasis
RankSubmodular ─── RankRelative ─── ObservationCalculus
```

## Results

```agda
-- HidingCertificate: coins r with C·r = 0, view o + M·r, witness differences W, offsets shift by A·W.
decide     : Certificate C M A W ⊎ Obstruction C M A W          -- Certificate: T with A·W ≈ (M·K C)·T
hides      : Certificate C M A W → ∀ o z → Law B o (offset o z)
necessary  : ∀ o → (∀ k → Law B o (λ i → o i + shift i k)) → Certificate C M A W
certificate⇒included : Certificate C M A W → Included C M A W     -- im (A·W) ⊆ im (M·K C)
included⇒certificate : Included C M A W → Certificate C M A W
obstructed : ∀ o (ob : Obstruction C M A W) → Law B o (λ i → o i + shift i (proj₁ ob)) → ⊥

-- FiniteFieldTransport
isField           : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙
solutions         : (∀ i → dotA (M i) x ≡ b i) ⇔ Solution M′ b′ (encode ∘ x)
fibre-cardinality : ∀ x₀ → (∀ i → dotA (M i) x₀ ≡ b i) → countF (solution? M′ b′) ≡ q ^ Solve.nullity M′

-- PresentationEquality
decide    : Equal H₁ H₂ ⊎ (separating vector)
same-form : Equal H₁ H₂ → form H₁ ≡ form H₂
from-form : form H₁ ≡ form H₂ → Equal H₁ H₂

-- ObservationCalculus
determined      : (rank (stackM B A) ≤ rank B) ⇔ Factors A B
data-processing : Factors A′ A → rank (stackM A′ B) ≤ rank (stackM A B)
conditioning    : rank (stackM (stackM A C) B) + rank B ≤ rank (stackM A B) + rank (stackM C B)

-- Polynomial.UnitNodeEvaluation (agda-polynomial-algebra), any commutative ring, unit-separated nodes
surjective : ∀ ps → Sep (nodes ps) → ∀ k → Σ Poly λ P → Lt (length ps + k) P × Fits P ps
unique     : ∀ ps → Sep (nodes ps) → ∀ p q → Lt (length ps) p → Lt (length ps) q → Fits p ps → Fits q ps → p ≈ₚ q
vandermonde-surjective : ∀ ps → Sep (nodes ps) → ∀ k → Σ c → All (λ d → horner (length ps + k) c (proj₁ d) ≈ proj₂ d) ps
```

Examples: `LinearAlgebra.HidingCertificateF2`, `LinearAlgebra.FiniteConstraintExamples`. Client: `Lattice.FlagCertificates` in agda-tensor-geometry.

## Not covered

- Composition of relations: `Presentation.Compose` in agda-tensor-geometry.
- The `Matrix` form of rectangular Vandermonde with an explicit right inverse stays in agda-tensor-geometry (`Arithmetic.RectangularVandermonde`); it uses that repository's inverse construction.

## Sources

ePrint 2025/1085, Section 4.1; ePrint 2026/2880, Section 5.1 and Appendix D.5 (affine views and joint-image criterion).
Lang, *Linear Algebra*, 3rd ed., Chapter IV (rank and factorization).
