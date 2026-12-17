# Fixed coordinates and trace-dual bases

Let σ be an automorphism of a finite field L, of exact order k > 0. Put K = {x ∈ L | σ(x) = x}. We want to compute elements bⱼ and cⱼ such that

    Tr(x) = ∑_{0 ≤ i < k} σⁱ(x)
    Tr(cᵢ bⱼ) = δᵢⱼ
    x = ∑_{0 ≤ j < k} bⱼ Tr(cⱼ x).

The trace coefficients belong to K. In particular these equations give coordinates over K without division by k. [OrbitBasis](../src/LinearAlgebra/OrbitBasis.agda) constructs both families. The implementation uses k = suc f, so f counts the shorter positive powers.

## Read the coordinates from a reduced matrix

[ReducedEchelon.Existence.reduce](../src/LinearAlgebra/ReducedEchelon/Existence.agda) returns a reduced matrix and coefficients expressing each family of rows in terms of the other. The reduced matrix omits zero rows. Each row has a rightmost pivot equal to one, and that pivot column is a unit column. For example, the rows (0,0), (1,1), (1,1) over 𝔽₂ reduce to (1,1) with pivot in the second column. A zero matrix reduces to the empty family.

The value of a linear combination at a pivot is its coefficient on that row. Thus a σ-transformed reduced row in the same span must equal the original row, since σ preserves the pivot entries zero and one. Conversely fixed reduced rows express each transformed generator in the original span. [Transport.Action.criterion](../src/LinearAlgebra/ReducedEchelon/Transport.agda) needs only a unital endomorphism. The companion theorem `equivariant` says reducing after applying σ gives the transformed reduced form.

For L represented by Fin q, form the k × q matrix X with Xᵢₓ = σⁱ(x). Applying σ cycles the rows, so every entry of its reduced form E is fixed. Let bⱼ be the field element indexing pivot column j. The identity map is the first row of X. Reading its coefficients at the pivots gives

    x = ∑ⱼ bⱼ Eⱼₓ.

Each row of X preserves K-linear combinations, hence so does each row of E. Applying row i of E to a sum ∑ⱼ bⱼ uⱼ with fixed uⱼ recovers uᵢ. Thus the bⱼ are independent and span. This argument uses only periodicity.

## Why the number of pivots equals k

Exact order says every positive power below k moves some element. On a finite field `FiniteTrace.search` finds such witnesses from proofs that the smaller powers are not the identity. Cancelling common initial powers separates every pair of orbit rows.

For a finite family χ of multiplicative characters, fix an index t. For each j ≠ t choose x with χₜ(x) ≠ χⱼ(x). As a function of i the expression

    (χᵢ(x) − χⱼ(x)) / (χₜ(x) − χⱼ(x))

equals one at t and zero at j. Multiplication by χᵢ(x) sends evaluation at y to evaluation at yx. Consequently the product of these expressions is a linear combination of evaluations. It isolates coefficient t in any linear relation among the characters. [CharacterIndependence.Family.select](../src/LinearAlgebra/CharacterIndependence.agda) constructs this combination. Applying independence to X gives full row rank, and [Finite.height](../src/LinearAlgebra/ReducedEchelon/Finite.agda) identifies elimination rank with the number of reduced rows.

## From interpolation to a trace dual

Isolate the identity character and sum the resulting coefficients against σⁱ(x). Each evaluation at y contributes Tr(yx). For a term a Tr(yx), expand a = ∑ⱼ bⱼ uⱼ with fixed uⱼ and move uⱼ inside the trace. Combining terms gives the desired cⱼ. This step only requires supplied spanning coordinates. It also works when the family is redundant.

With independence, use uniqueness of coordinates on x = bⱼ to get Tr(cᵢ bⱼ) = δᵢⱼ. If Gᵢⱼ = Tr(bᵢ bⱼ) and Hᵢⱼ is coordinate j of cᵢ, then HG = I. [TraceGram.Basis](../src/LinearAlgebra/TraceGram.agda) applies `SquareInverse.left⇒right` to obtain GH = I. Both matrices have fixed entries.

[TraceExample](../src/LinearAlgebra/TraceExample.agda) checks why exact order matters. On 𝔽₂ the identity has order one and its one-term trace is the identity. Two is also a period, but x + x = 0 for every x. The two-term pairing is degenerate.

## Scope and sources

The finite algorithm enumerates q elements and reduces a k × q matrix. For large fields with a supplied basis, [TraceDual.Reconstruction](../src/LinearAlgebra/TraceDual.agda) avoids that enumeration. Its interpolation expression can grow exponentially with k. For a Frobenius application the caller must supply the field operations and exact order. The formalized scalar field is the fixed subfield. Identifying that subfield with a particular presentation of the prime field is a separate step.

These are constructive counterparts of established results. The [Stacks Project, Tag 0CKL](https://stacks.math.columbia.edu/tag/0CKL) treats character independence, [Tag 09I3](https://stacks.math.columbia.edu/tag/09I3) the fixed-field degree, and [Tag 0BIL](https://stacks.math.columbia.edu/tag/0BIL) the trace pairing. Related Mathlib statements are [linearIndependent_monoidHom](https://github.com/leanprover-community/mathlib4/blob/35ec9f9683d3b0b7779e3c3cad1eee404e19498b/Mathlib/LinearAlgebra/LinearIndependent/Basic.lean#L517), [FixedPoints.finrank_eq_card](https://github.com/leanprover-community/mathlib4/blob/35ec9f9683d3b0b7779e3c3cad1eee404e19498b/Mathlib/FieldTheory/Fixed.lean#L342) and [traceForm_nondegenerate](https://github.com/leanprover-community/mathlib4/blob/35ec9f9683d3b0b7779e3c3cad1eee404e19498b/Mathlib/RingTheory/Trace/Basic.lean#L498). Here the trace is defined directly by the automorphism sum.
