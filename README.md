# agda-linear-algebra

Constructive linear algebra over finite fields in Agda, checked with
`--safe --without-K`. Fields are given as a commutative ring structure on
`Fin q` with decidable inverses (`isField`, `inverse`, `nontrivial`).
Depends on the Agda standard library,
[agda-number-theory](https://github.com/verify-right/agda-number-theory)
(valuations),
[agda-probability](https://github.com/verify-right/agda-probability)
(`Matrix.Base`, `Probability.*` supply matrices over semirings and finite
counting) and
[agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra).

## Main results

See `docs/THEOREM-INDEX.md` for every module.

| Module | Result |
|---|---|
| `Semilinear.*` | semilinear maps F(x) = A·σ(x): representation, iteration, twisted basis change, cyclic descent; tutorial `docs/Semilinear.md` |
| `Algebra.EuclideanSmith` | Smith normal form over any effective Euclidean domain, with ℤ and F[X] instances; tutorial `docs/EuclideanSmith.md` |
| `LinearAlgebra.ArtinSchreier`, `ArtinSchreierMatrix` | `0 → F → K → K → F → 0` exact for finite fields, explicit solutions of x^q − x = y; tutorial `docs/ArtinSchreier.md` |
| `LinearAlgebra.Elimination` | Gaussian elimination: echelon shape, kernel parametrization, `rank + nullity = n` |
| `LinearAlgebra.EncodeLinear`, `KernelBasis` | kernel generators `K` and coordinates `S` as matrices: `H K = 0`, `S K = I`, `K S x = x` on the kernel |
| `LinearAlgebra.ImageCount`, `KernelCount`, `RankMono` | image and kernel sizes, `rank (M A) ≤ rank A` |
| `LinearAlgebra.RankTranspose` | rank factorization `A = C E`, `rank Aᵀ = rank A`, `rank I = k` |
| `LinearAlgebra.RankMinors`, `Matrix.CauchyBinet` | rank by nonzero minors; right inverse of a matrix with nonzero determinant |
| `Matrix.Compound`, `Matrix.Compound.BaseChange` | minors `det A_{I,J}`, Cauchy–Binet for arbitrary minors, `C_d(AB) = C_d(A) ⊛ C_d(B)`, identity and transpose laws, vanishing of wide minors, base change, Gram identity `det(AᵀA) = Σ_K det(A_K)²` |
| `Matrix.CayleyHamilton`, `Matrix.Evaluation` | Cayley–Hamilton over a commutative ring; polynomials coprime to the characteristic polynomial are invertible at the matrix |
| `LinearAlgebra.RankCertificate` | `Certificate A r`: factorization through `r` dimensions and a nonzero `r × r` minor give `rank A = r` |
| `Matrix.Kronecker`, `Matrix.KroneckerVec` | mixed-product law, vectorization and Roth's column lemma |
| `LinearAlgebra.TensorKernel` | `{C | A C = 0, C B = 0}` is parametrized by `ν(A) × ν(Bᵀ)` matrices |
| `LinearAlgebra.KernelDimension` | nullity from a two-sided parametrization, without counting |
| `LinearAlgebra.TensorKernelNullity` | nullity of `C ↦ (A C, C B)` is `ν(Bᵀ) ν(A)` |
| `LinearAlgebra.HypergraphDimension` | ranks of the hypergraph-product boundary maps over any finite field and the dimension formula |
| `Matrix.MaximalMinor`, `Matrix.MinorInterpolation` | maximal minors and interpolation from them |
| `Integer.Hermite`, `Arithmetic.SmithProduct`, `Arithmetic.SmithPAdic` | Hermite normal form; Smith determinants of products divide; invariant factors prime by prime |
| `Presentation.*` | finite presentations of modules by matrices: composition, parallel sums, duality |

`Everything.agda` imports all modules.

## Provenance

The modules were copied unchanged from the `minor-inverse` branch of
agda-math (commit `17319ac`); module names and statements are preserved.
Source citations are in each module header (OpenAI math `2c4c41b`,
Mathlib, textbooks).

The integer-matrix, Smith-form and presentation modules (242) were copied unchanged from
agda-tensor-geometry (commit `14c08ba`).

## Checking

    agda --library-file=<file listing standard-library, agda-probability,
         agda-linear-algebra> src/Everything.agda

## ATG work

The ATG library uses `Integer.Smith.smith` to enumerate images and inhabited fibres modulo prime powers, including rectangular matrices and zero blocks. It also constructs saturation bases and finite quotient representatives from the Smith certificate. Rank and minor certificates are also inputs to the planned integer-matrix comparison.
