# Semilinear algebra

Let R be a commutative ring and σ a ring endomorphism of R. A map F between R-modules is **σ-semilinear** when

    F(x + y) = F x + F y,     F(a·x) = σ(a)·F(x).

For σ the identity this is linearity. The main example is R a finite field and σ the Frobenius x ↦ x^q, where semilinear maps are the φ-modules and F-isocrystals of Galois theory and p-adic Hodge theory.

References: N. Bourbaki, *Algebra I*, Ch. II, §1.13 (semilinear maps and their matrices); J.-P. Serre, *Local Fields*, Ch. X, §1 (cocycles for a cyclic group); J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, §8.1 (iteration and base change for σ-linear operators).

## Matrices

Write σ(A) for σ applied to each entry of A. Each matrix A gives the σ-semilinear map

    F_A(x) = A · σ(x),

and conversely every σ-semilinear map on R^n is of this form for exactly one A, whose columns are the values on the standard basis ([Map](../src/Semilinear/Map.agda): `matrix-semi`, `represent`, `rep-act`). The proof expands x as a combination of basis vectors and moves the coefficients out through `hom-·`; this uses that σ is a ring homomorphism, and that σ fixes the entries of the identity matrix.

Composition multiplies the twists and twists the inner matrix:

    F_A ∘ F_B = F_{A·σ(B)} ∘ σ          (`Matrix.compose`, `Map.act-∘`).

So semilinear maps do not form a category with a fixed twist; they are graded by the monoid of endomorphisms of R.

Three rules follow by induction from the composition law ([Matrix](../src/Semilinear/Matrix.agda)):

| | |
|---|---|
| iteration | F_A^n(x) = Aₙ·σⁿ(x) with Aₙ = A·σ(A)·…·σ^(n−1)(A) (`iterate`) |
| twisted basis change | B′·F_A(B·y) = F_{A′}(y) with A′ = B′·A·σ(B) (`change`) |
| determinants | det σ(A) = σ(det A), det A′ = det B′·det A·σ(det B), det Aₙ = det A·σ(det A)·…·σ^(n−1)(det A) (`det-σ`, `det-change`, `det-iterate`) |

The determinant results reuse `Matrix.Determinant.Hom.det-hom`: σ is a ring homomorphism, and the determinant commutes with those.

## Tensor products and direct sums

σ applied entrywise distributes over the Kronecker product and over the block sum A ⊕ B, so iteration does too:

    (A ⊗ B)ₙ = Aₙ ⊗ Bₙ,     (A ⊕ B)ₙ = Aₙ ⊕ Bₙ      ([Tensor](../src/Semilinear/Tensor.agda): `pow-⊗`, `pow-⊕`).

The Kronecker product and its mixed product law come from `Matrix.Kronecker`. The block sum is defined here, with its product law (A ⊕ B)(C ⊕ D) = AC ⊕ BD (`⊕-·`), proved by splitting each index into the two blocks and discharging the two off-diagonal blocks as zero sums.

## Finite cyclic descent

Suppose σ^d = id. Then

    F_A^d = id   ⟺   A·σ(A)·…·σ^(d−1)(A) = I         ([Cocycle](../src/Semilinear/Cocycle.agda): `cocycle`, `from-cocycle`).

Left to right is immediate from `iterate` applied to the identity matrix; right to left substitutes the condition back. The right-hand side is the explicit **cocycle condition**: the d-th iterate matrix is the identity.

Hilbert's Theorem 90 states that such a cocycle is a coboundary, A = B⁻¹·σ(B). That is **not proved here**.

**Invertibility is not enough.** Over 𝔽₄ = 𝔽₂(ω) with σ(x) = x², the matrix

    A = [[0, 1], [ω, 0]]

is invertible — A·A = ω·I and ω is a unit — but A·σ(A) = [[ω², 0], [0, ω]] ≠ I, so F_A² ≠ id and A carries no descent datum ([CocycleF4](../src/Semilinear/CocycleF4.agda): `invertible`, `no-cocycle`, `no-descent`). Every entry is checked by evaluation.

Over 𝔽₄ this needs a 2 × 2 matrix: in the 1 × 1 case x·σ(x) = x³ = 1 for every x ≠ 0, which is Hilbert 90 for 𝔽₄/𝔽₂. That is special to 𝔽₄, not a general fact about size. Over 𝔽₉ with σ(x) = x³ a 1 × 1 example exists: the norm a ↦ a·σ(a) = a⁴ is onto 𝔽₃ˣ, so some a has a⁴ = −1, and then F(x) = a·σ(x) satisfies F² = −id, which is bijective with no nonzero fixed vector. Only the 𝔽₄ example is formalized here.

## What is not covered

The other half of descent — that under F^d = id every vector is a combination, with coefficients in the fixed field, of F-fixed vectors — is proved for the entrywise twist (A = I) in `Algebra.FrobeniusDescent` and `Algebra.FrobeniusDescentExact` of agda-tensor-geometry, which build on `LinearAlgebra.OrbitBasis` here. Those modules are not imported: agda-tensor-geometry depends on this library, so a statement combining them belongs there. For general A the corresponding result is Hilbert 90, which is open in this development.
