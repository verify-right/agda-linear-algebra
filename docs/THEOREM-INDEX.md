# Theorem index

Modules of `agda-linear-algebra` with the first line of each module header; the header states the theorem, proof idea and references. Executable examples are in the `*Example` modules. All modules check with `--safe --without-K`; there are no postulates.

## Key theorems by topic

| Statement | Module.name |
|---|---|
| det(AB) = det A · det B | `Matrix.Determinant.det-mul` |
| G(AB) = det A · G(B) for alternating multilinear G; det is the only one with value 1 at I | `Matrix.Determinant.Multilinear.alternating-times`, `alternating-unique` |
| det [P C; 0 S] = det P · det S | `Matrix.Determinant.BlockTriangular.det-ut` |
| det(Aᵀ) = det A | `Matrix.Determinant.Transpose.det-transpose` |
| Cauchy–Binet: det(AB) = Σ_S det(B_S) det(A^S) | `Matrix.CauchyBinet.cauchy-binet` |
| Cauchy–Binet for arbitrary minors, rectangular A, B | `Matrix.Compound.minor-product` |
| C_d(AB) = C_d(A) ⊛ C_d(B); C_d(I) = δ; C_d(Aᵀ) = C_d(A)ᵀ | `Matrix.Compound.compound-product`, `compound-identity`, `minor-transpose` |
| d × d minors of a product through Fin k vanish for d > k | `Matrix.Compound.minor-wide` |
| f(det A_{I,J}) = det (f A)_{I,J} for ring homomorphisms f | `Matrix.Compound.BaseChange.minor-hom` |
| det(AᵀA) = Σ_K det(A_K)² (Gram identity) | `Matrix.Compound.gram-determinant` |
| Cayley–Hamilton: χ_A(A) = 0 over a commutative ring | `Matrix.CayleyHamilton.cayley-hamilton` |
| 1 = s·p + t·χ implies s(A) is a left inverse of p(A) | `Matrix.CayleyHamilton.coprime-inverse` |
| Regular representation: M(a⊙b) = M a · M b, M 1 = I, a ↦ M a linear | `Algebra.FiniteFree.M-mul`, `M-one`, `M-+`, `M-scale` |
| Tr(a+b) = Tr a + Tr b; N(a⊙b) = N a · N b; N 1 = 1 | `Algebra.FiniteFree.trace-+`, `norm-mul`, `norm-one` |
| N a invertible ⇒ a is invertible (adjugate formula) | `Algebra.FiniteFree.unit-criterion` |
| det of a 2 × 2 matrix | `Matrix.Determinant.Two.det-2` |
| Quadratic algebra θ² = Aθ + B: Tr(u+vθ) = 2u + Av, N = u² + Auv − Bv², z·z̄ = N, N z̄ = N z, disc = A² + 4B | `Algebra.QuadraticAlgebra.trace-quad`, `norm-quad`, `conj-product₀`, `conj-product₁`, `norm-conj`, `disc-quad` |
| Coprime a, b with a·b = cⁿ⁺¹ ⇒ a = dⁿ⁺¹·η, η a unit (gcd argument, no unique factorization) | `Algebra.CoprimePower.coprime-power` |
| Coprime integers with product an odd power are odd powers | `Algebra.CoprimePowerInteger.integer-coprime-odd-power` |
| Extended Euclid from division with remainder and a measure: g = s·a + t·b with cofactors | `Algebra.EuclideanDomain.gcd-cert` |
| x² = 5y² in ℕ forces x = y = 0; u² + uv − v² = 0 forces u = v = 0 | `Integer.SqrtFive.sq5`, `norm-zero` |
| Balanced division: 2·\|t − q·m\| ≤ m | `Integer.BalancedDivision.balanced`, `balanced-signed` |
| ℤ[φ] is a commutative ring; N(zw) = N z · N w; b ≠ 0 ⇒ N b ≠ 0 | `Algebra.GoldenInteger.isRing`, `Algebra.GoldenEuclid.N-mul`, `norm-nonzero` |
| Norm-Euclidean division in ℤ[φ]: a = bq + r, \|N r\| < \|N b\|; extended gcd | `Algebra.GoldenEuclid.divide`, `golden-euclidean`, `golden-gcd` |
| Shortest connection polynomial (linear recurrence) of a finite sequence by solving an affine system; equivalence with gaps of c·a | `Algebra.Polynomial.RecurrenceSynthesis` |
| Krylov sequences and prefixes of a matrix | `Matrix.Krylov`, `Matrix.KrylovSequence`, `Matrix.KrylovPrefix` |
| Padé approximation and rational reconstruction by early-stopped Euclid | `agda-polynomial-algebra: Algebra.Polynomial.RationalReconstruction`, `LinearRecurrence` |
| A gcd certificate gives g = s·a + t·b, g ∣ a, g ∣ b and the greatest-divisor property | `Algebra.CoprimePower.gcd-bezout`, `gcd-left`, `gcd-right`, `gcd-greatest` |
| Sized Euclidean hypotheses (`Algebra.EuclideanGCD`) give a `Euclidean` structure when size respects ≈; certificates give `EuclideanGCD.GCD` | `Algebra.EuclideanBridge.euclidean-from-size`, `to-sized-gcd` |
| ℤ[φ] ≅ `Ring.QuadraticOrder` with t = 1, n = −1 (products, norm, conjugate) | `Algebra.GoldenBridge.toQ-⊗`, `toQ-norm`, `toQ-conj` |
| Lagrange identity (Σaᵢ²)(Σbⱼ²) − (Σaᵢbᵢ)² = Σ_{j<i}(aᵢbⱼ − aⱼbᵢ)²; ordered Cauchy–Schwarz | `Algebra.LagrangeIdentity.lagrange`, `Algebra.OrderedSums.cauchy-schwarz`, `weighted-cauchy` |
| Divisibility budgets of matrix products: pᵅ ∣ Aᵢⱼ, pᵝ ∣ Bⱼₖ ⇒ p^μ ∣ (AB)ᵢₖ | `Matrix.DivisibilityBudget.product-budget`, `uniform-budget` |
| Ultrametric bound for sums and matrix–vector products | `Matrix.UltrametricBound.sum-bound`, `mulVec-bound` |
| Interval enclosure of linear combinations, certificate checker | `Certificate.IntervalSum.combination-sound`, `check-sound` |
| Abel summation (first and second order) | `Algebra.AbelSummation.abel`, `abel₂` |
| Fix(x ↦ x^q) on K equals the embedded base field F (root bound for X^q − X) | `LinearAlgebra.FrobeniusFixedField.fixed-preimage`, `fixed-equivalence` |
| q = p^k, p·1 = 0 ⇒ x ↦ x^q is additive and multiplicative; Φ^d = id | `LinearAlgebra.FrobeniusAdditive.Φ-add`, `Φ-mul`, `Φᵈ` |
| Trace polynomial Σ_{i<d} X^(q^i) has degree q^(d−1) | `LinearAlgebra.FrobeniusTrace.Tpoly-degree`, `eval-Tpoly` |
| Euler criterion for |F| = 2E+1: x ≠ 0 ⇒ x^E = ±1; x is a nonzero square iff x^E = 1; x^E = 1 ⇒ x is a square | `LinearAlgebra.EulerCriterion.power-dichotomy`, `cover`, `square-iff-power-one`, `square-of-power-one`, `nonsquare-power` |
| Tr : K → F is F-linear and surjective (no division by d) | `LinearAlgebra.TraceSurjective.tr-add`, `tr-scale`, `tr-surjective` |
| Artin–Schreier / additive Hilbert 90: Tr(Φx − x) = 0; Tr y = 0 ⇒ Φx − x = y (explicit x); solution sets are F-cosets | `LinearAlgebra.ArtinSchreier.trace-difference`, `solve`, `Fibre` |
| Coordinates: T·D = 0, im D = ker T, ker D = F·[1] | `LinearAlgebra.ArtinSchreierMatrix.trace-after-difference`, `image-exact`, `kernel-scalar` |
| σ-semilinear F(x) = A·σ(x): composition, iteration Aₙ = A σ(A)…σⁿ⁻¹(A), twisted basis change, det transport | `Semilinear.Matrix.compose`, `iterate`, `change`, `det-change`, `det-iterate` |
| Every σ-semilinear map of free modules is x ↦ A·σ(x) for a unique A | `Semilinear.Map.represent`, `rep-act` |
| Iteration commutes with tensor products and direct sums | `Semilinear.Tensor.pow-⊗`, `pow-⊕` |
| Cyclic descent: F_A^d = id ⟺ A·σ(A)·…·σ^(d−1)(A) = I (σ^d = id) | `Semilinear.Cocycle.cocycle`, `from-cocycle` |
| Invertibility does not imply descent: A = [[0,1],[ω,0]] over 𝔽₄ | `Semilinear.CocycleF4.no-descent` |
| Smith normal form over an effective Euclidean domain: U·A·V = D diagonal with a divisibility chain | `Algebra.EuclideanSmith.smith`, `chain`, `off-diagonal` |
| Pivots normalized by units: the integer form comes out positive | `Algebra.EuclideanSmithNormal.smith-normal`, `Integer.SmithPositive.positive` |
| The product of the first k pivots is a gcd of the k × k minors; invariant factors unique up to units | `Algebra.SmithDivisors.Divisors.divides`, `greatest`, `associate` |
| Determinantal divisors are invariant under change of presentation | `Algebra.SmithPresentation.monotone`, `same-prefix` |
| Instances: ℤ with the absolute value, F[X] with the degree | `Integer.EuclideanInstance.measure`, `Algebra.PolynomialEuclidean.measure` |
| Trace form is bilinear: Tr(xy) = Σ xᵢ Gᵢⱼ yⱼ with Gᵢⱼ = Σₖₗ cᵢₗₖ cⱼₖₗ | `Algebra.FiniteFree.TraceForm.trace-form` |
| Change of basis: Gram(f) = PᵀGP and disc f = det(P)²·disc e (P arbitrary) | `Algebra.FiniteFree.Discriminant.gram-change`, `disc-change` |
| Companion matrix of a monic f annihilates f over any commutative ring, without Cayley–Hamilton | `Matrix.Companion.companion-annihilates`, `H-comm`, `C-left`, `C-right` |
| Hankel matrices of u·Aᵏ·v have rank ≤ n over a finite field | `Matrix.HankelRank.hankel-factors`, `hankel-rank` |
| Resultant with a monic f as norm in R[X]/(f): Res(f,p) = det p(C_f) is multiplicative, 1 ↦ 1 and invariant under p ↦ p + h·f | `Matrix.Resultant.res-mul`, `res-one`, `res-reduce`, `ev-monic` |
| Rank-deficient matrix has a nonzero kernel vector (generalizes wide systems); finite-prefix Hankel dependence: rank ≤ L ⇒ nonzero c with Σ cᵢ s_{i+j} = 0 for j < M | `LinearAlgebra.WideKernel.rank-deficient-kernel`, `Matrix.HankelRank.hankel-dependence`, `realization-dependence` |
| A unit a + bφ of ℤ[φ] with 5 ∣ b is a fifth power, by descent on |b| (multiply by φ⁵ or ψ⁵); no classification of units | `Algebra.GoldenUnitRoot.unit-reduce`, `unit-root`, `core` |
| rank by nonzero minors over a finite field | `LinearAlgebra.RankMinors` |

Provenance: `Matrix.CayleyHamilton`, `Matrix.Evaluation`, `Matrix.Krylov*`, `Algebra.Polynomial.RecurrenceSynthesis` and `LinearAlgebra.WideKernel`, `Algebra.{LagrangeIdentity,OrderedSums,SaturatedQuadratic,RationalOrder,AbelSummation,RangeSum}`, `Matrix.{DivisibilityBudget,UltrametricBound}`, `Certificate.IntervalSum` and `Combinatorics.InvolutionSum` are ported unchanged from `agda-math` (fc4e258). `agda-math`'s `Matrix.GramDeterminant` (det(AAᵀ) = Σ det(A^S)²) is not ported: it is `Matrix.Compound.gram-determinant` applied to Aᵀ. The univariate polynomial modules `Algebra.Polynomial.*` live in `agda-polynomial-algebra` (pinned d9a277b on branch atg12-recurrence, base fe8875a on origin/develop). `Matrix.Compound` is new.

## All modules

### Algebra

| Module | Summary |
|---|---|
| `Algebra.GoldenUnitRoot` | Fifth roots of units of ℤ[φ] with 5 ∣ im, without classifying units. |
| `Algebra.FiniteFree.Discriminant` | Discriminant of a finite free commutative algebra and change of basis. |
| `Algebra.FiniteFree.TraceForm` | The trace form of a finite free commutative algebra. |
| `Algebra.RangeSum` | Sums and products over ranges of naturals, Σ_{j<n} f j and ∏_{j<n} f j, |
| `Algebra.AbelSummation` | Abel summation with tail sums. |
| `Algebra.RationalOrder` | The rationals as an ordered ring for `Algebra.OrderedSums` and |
| `Rational.IntegerEmbedding` | ℤ → ℚ, z ↦ z/1, is an injective ring homomorphism that preserves and reflects the order |
| `Algebra.SaturatedQuadratic` | Jensen's inequality for the saturated quadratic, via affine minorants. |
| `Algebra.LagrangeIdentity` | Lagrange's identity and the weighted variance identity. |
| `Algebra.OrderedSums` | Finite inequalities in ordered commutative rings. |
| `Algebra.GoldenBridge` | ℤ[φ] as the quadratic order ω² = tω − n with t = 1, n = −1. |
| `Algebra.EuclideanBridge` | Relation between the two extended-Euclid developments. |
| `Algebra.Polynomial.RecurrenceSynthesis` | Reference synthesis of the shortest connection polynomial. |
| `Algebra.GoldenEuclid` | Norm-Euclidean division in G = ℤ[φ]. |
| `Algebra.GoldenInteger` | The ring G = ℤ[φ], φ² = φ + 1, as pairs u + vφ of integers. |
| `Algebra.EuclideanDomain` | Extended Euclidean algorithm over an effective Euclidean domain. |
| `Algebra.CoprimePowerInteger` | Coprime integers whose product is an odd power are odd powers. |
| `Algebra.CoprimePower` | Coprime factors of a power are associated to powers. |
| `Algebra.QuadraticAlgebra` | Quadratic algebras R[θ]/(θ² − Aθ − B) as finite free algebras. |
| `Algebra.FiniteFree` | The regular representation of a finite free commutative algebra. |
| `Algebra.Alternating` | Alternating and symmetric functions of words. |
| `Algebra.Polynomial.Base` | Univariate polynomials with coefficient-level equality. |
| `Algebra.Polynomial.Congruence` | Congruences of polynomials, quotient rings A[X]/(f) and the Chinese |
| `Algebra.Polynomial.Degree` | Degrees of polynomials with coefficient-level equality. |

### Asymptotic

| Module | Summary |
|---|---|
| `Asymptotic.Cancellation` |  |
| `Asymptotic.Flatten` |  |
| `Asymptotic.Interval` |  |
| `Asymptotic.Logic` |  |
| `Asymptotic.Naturals` | A strict increase from m to m+1 doubles the mth power for m>0. |
| `Asymptotic.Order` |  |
| `Asymptotic.Preorder` |  |
| `Asymptotic.Rate` | A modulus at precision q guarantees q f(n) ≤ n beyond the threshold. |
| `Asymptotic.Selection` |  |
| `Asymptotic.Strassen` |  |

### Counting

| Module | Summary |
|---|---|
| `Counting.FilterLemmas` | Occurrences in filtered lists. |
| `Counting.Finite` | Counting on finite types, invariance under bijections. |
| `Counting.FiniteBridge` | From enumerations to agda-probability finite setoids. |
| `Counting.FunctionCount` | Counting finite functions without function extensionality. |
| `Counting.InjectionSum` | Sums along an injection with decidable image. |
| `Counting.Parametrized` | Counting a subset through a parametrization. |
| `Counting.PartialBijectionSum` | Sums along a bijection between decidable subsets. |
| `Counting.ProductOnce` | Products of enumerations: if xs lists A and ys lists B (each element once), `cartesianProduct xs ys` lists A × B once. |
| `Counting.WeightedFinite` | Weighted sums over enumerated finite types, in a commutative monoid. |

### Freyd

| Module | Summary |
|---|---|
| `Freyd.Cokernel` | Cokernel of a Freyd map f : A → B is the presentation [ρB ; datum f] (relations of B together with the image of f). |
| `Matrix.VecSystem` | `vec-cong`, `vec-reflects`, `equation⇔`, `solvable⇔` | The two-sided equation A·X·Bᵀ ≋ C and the one-sided Kronecker system (B ⊗ A)·vec X ≐ vec C have the same solutions (the vec trick; Posur, arXiv:1712.03492v1, Theorem 6.9, with the Kronecker homomorphism structure of his Example 6.5). | 1.2 s |
| `Freyd.KernelTransfer` | `RowKernel`, `transfer`, `diag`, `Annihilators`, `diagonal` | Weak row kernels transfer along matrix equivalence U·A·V = D, and a diagonal matrix whose pivots have principal annihilators has the diagonal of annihilator generators as its row kernel. Together with `Algebra.ChainSmith.smith` or `Integer.Smith` this is the common content of `Integer.WeakKernel` and `Freyd.FieldKernel`. | 1.2 s |
| `Freyd.KernelTransferExample` | `kernel-00`, `kernel-11` | Row kernel of diag (2, 0) over ℤ, read off by `refl`. | 1.2 s |
| `Freyd.SmithKernelExample` | `K-second-row-left`, `K-second-row-right` | Weak kernel of the all-ones 2 × 2 integer matrix through its Smith form: spanned by (−1, 1), computed by `transfer` and read off by `refl`. | 1.3 s |
| `Freyd.Hom` | `Φ`, `Ψ`, `Θ`, `rows`, `hom`, `element`, `element-datum`, `fromRow`, `fromRow-element` | The Hom object of two presentations: the preimage of the row space of Ψ under Φ, modulo the Θ-image and the syzygies of the generators (Posur, arXiv:1712.03492v1, Construction 6.13 with the Kronecker homomorphism structure). Maps give elements and elements give maps, with the datum preserved. Injectivity modulo relations is not proved. | 1.2 s |
| `Freyd.HomExample` | `round-trip` | Hom(ℤ/2, ℤ/4) over ℤ: multiplication by 2 survives the round trip through the Hom object, by `refl` (2.3 s, 1.0 GB). | 2.3 s |
| `Freyd.ChainKernelExample` | `K-00`, `K-11` | Row kernel of diag (2, 4) over the chain ring ℤ/8 is diag (4, 2); the annihilator conditions are decided by exhaustive search. | 1.3 s |
| `Freyd.LinearSystem` | `Solution`, `Reduced`, `to`, `from`, `solution⇔reduced`, `decide` | The two-sided equation β ∘ X ∘ α ≈P γ over presentations is equivalent to a matrix system whose unknowns are the datum, the respecting witness and the `≈P` slack (Posur, arXiv:1712.03492v1, Theorem 6.3). No hypotheses on the base; decidability transfers along the equivalence. | 1.1 s |
| `Freyd.Epi` | `Split`, `split⇒epi`, `π-split`, `π-epi`, `Kills`, `Colift.colift`, `Colift.colift-factors` | Split epimorphisms of presentations: a section modulo relations cancels on the right; the cokernel projection is split (Posur, arXiv:1712.03492v1, Lemma 3.7); and the colift along a split epi of a map that annihilates what the epi annihilates (Construction 3.14), completing the abelian pair with `Freyd.Factor.factor`. | 1.4 s |
| `Freyd.EpiExample` | `u-datum` | Colift along ℤ → ℤ/2 over ℤ; the colifted datum is the identity by `refl`. | 1.3 s |
| `Freyd.Reduction` | `reduce`, `reduce-map`, `to`, `from`, `to-from`, `from-to` | Extension of scalars along R → R/(a) on presentations, and its right exactness: `coker (reduce-map a f)` and `reduce a (coker f)` have the same relation rows and are isomorphic by the identity datum. | 1.3 s |
| `Freyd.ReductionExample` | `row-3e`, `inner-2e`, `to-datum` | ⟨e \| 2e⟩ reduced modulo 3 over ℤ, rows and identity datum by `refl`. | 1.3 s |
| `Freyd.ColumnImage` | Column coordinates for the relative presentation. No injectivity of B |
| `Freyd.Division` | CoqEAL theory/coherent.v, dvdmxP, and theory/fpmod.v, eqmor. |
| `Freyd.F2` | The field 𝔽₂ on Fin 2 and a worked kernel: the left kernel of a 2×2 matrix of rank 1. |
| `Freyd.Factor` | CoqEAL fpmod.v factorP, with monicity expressed on arbitrary rows. |
| `Freyd.FieldKernel` | Weak kernels over a finite field Fin q (`LinearAlgebra.KernelBasis`): the left kernel of M is the transpose of the |
| `Freyd.Homology` |  |
| `Freyd.HomologyPresentation` |  |
| `Freyd.Kernel` | Kernel of a Freyd map from two weak kernels (row-matrix form of Posur's construction, Appl. Categ. Struct. 29 (2021), §3). |
| `Freyd.Monic` |  |
| `Freyd.Presentation` | Finitely presented modules as presentation matrices and the maps between them (Freyd-category style). |
| `Freyd.RelativeImage` | A presentation of row(B)/(row(B) ∩ row(A)), allowing redundant B. |
| `Freyd.RelativeQuotient` | Quotient a relative image by lifted rows, or impose the rows first. |
| `Freyd.RingBridge` | Over a ring, equality of Freyd maps modulo relations has the one-sided form  datum f = datum g + H·ρB. |
| `Freyd.RowIntersection` |  |
| `Freyd.RowIntersectionF2` |  |
| `Freyd.SecondIsomorphism` |  |

### Integer

| Module | Summary |
|---|---|
| `Integer.BalancedDivision` | Division with a balanced remainder: for t ∈ ℤ and m > 0 there is q ∈ ℤ |
| `Integer.SqrtFive` | √5 is irrational, constructively: x² = 5y² in ℕ forces x = y = 0. |
| `Integer.BatchMembership` | A single positive multiplier for all columns, with a matrix of lifts. |
| `Integer.Bezout` | Extended Euclidean algorithm with a Bézout certificate. |
| `Integer.ColumnBudget` |  |
| `Integer.Division` |  |
| `Integer.Hermite` | Hermite normal form of integer matrices of any shape and rank, by row |
| `Integer.HomologyFactors` |  |
| `Integer.ImageMembership` | For a column Y, compute the nonnegative generator of |
| `Integer.Kernel` | Integer kernel vectors from the Hermite normal form of the transpose: |
| `Integer.Operations` | Elementary operations on integer matrices with their inverses: |
| `Integer.PresentationFactors` | Relation matrices may have different numbers of rows. |
| `Integer.PrincipalIdeal` | A generator of a finitely generated integer ideal with coefficients |
| `Integer.RelativeSmith` | Saturation and preimage commute, with the same multiplier. |
| `Integer.Restored` |  |
| `Integer.Retention` |  |
| `Integer.SaturationLaws` | Saturated image inclusion is a preorder preserved by linear maps. |
| `Integer.Smith` | Smith normal form of integer matrices of any shape and rank. |
| `Integer.SmithDivisors` | Determinantal divisors, compare CoqEAL Smith_gcdr_spec. |
| `Integer.SmithPrefix` | Every k-row by k-column compression is divisible by the first |
| `Integer.SmithUnique` | CoqEAL Smith_unicity specialized to nonnegative integer pivots. |
| `Integer.TwoError` | All matrices are numerators. Store the corrected approximation C. |
| `Integer.WeakKernel` | Weak (left) kernels of integer matrices from the Smith certificate U·A·V = D, any shape. |

### LinearAlgebra

| Module | Summary |
|---|---|
| `LinearAlgebra.WideKernel` | A system with more unknowns than equations has a nonzero solution. |
| `LinearAlgebra.AdaptedBasis` | Adapted basis of a square-zero matrix (atg_11_2 §2 E). |
| `LinearAlgebra.AdaptedBasisReindex` | The adapted basis in the standard index set (atg_11_2 §2 E). |
| `LinearAlgebra.AffineSolve` | Deciding A·x = b and parametrizing its solutions. |
| `LinearAlgebra.AffineView` | Laws of affine views of a uniform vector. |
| `LinearAlgebra.BasisCompletion` | Completing independent columns to a basis (atg_11_2 §2 E, first step). |
| `LinearAlgebra.BivariantRank` | Finite-field counterparts of Li, Theorem 3.4 and Corollary 6.4. |
| `LinearAlgebra.BivariantRankF2` |  |
| `LinearAlgebra.BlockIdentity` | Block calculus for matrices indexed by Fin (a + b): products of `vcat` and `hcat`, the identity in blocks, and case analysis. |
| `LinearAlgebra.CharacterIndependence` | Artin–Dedekind independence by interpolation on a finite family. |
| `LinearAlgebra.ColumnReplace` | Replacing one column of the identity: an invertible matrix sending e_i to x. |
| `LinearAlgebra.ConditionalAffine` | Uniform vectors conditioned on a linear system, seen through an affine map. |
| `LinearAlgebra.ConditionalFibre` | Fibre sizes of a conditioned affine view. |
| `LinearAlgebra.ConditionalGluing` |  |
| `LinearAlgebra.ConditionalIndependence` |  |
| `LinearAlgebra.ConditionalInformation` | Conditional information of linear observations over 𝔽_q, in q-ary symbols, without logarithms. |
| `LinearAlgebra.ConditionalInformationF2` |  |
| `LinearAlgebra.ConditionalMutualInformation` |  |
| `LinearAlgebra.Conjugation` | Conjugation by an invertible matrix: δ ↦ g·δ·h with g·h = h·g = I. |
| `LinearAlgebra.CyclicTrace` | The trace recurrence agrees with the additive twisted trace. A period |
| `LinearAlgebra.DataDuality` | Equality half of the multiplicity-code duality for arbitrary `PairingData.Data` (a product of heterogeneous variables). |
| `LinearAlgebra.DotAlgebra` | Linearity of the dot product over sums and differences of rows. |
| `LinearAlgebra.Elimination` | Gaussian elimination over a discrete field and the kernel parametrization. |
| `LinearAlgebra.EncodeLinear` | The kernel parametrization is linear. |
| `LinearAlgebra.FactoredSquareZero` | Square-zero matrices X = C·E with C left invertible and E right invertible. |
| `LinearAlgebra.Factorization` | Linear factorization through a matrix: G = F·S iff ker S ⊆ ker G. |
| `LinearAlgebra.FactorizationTorsor` | Full-rank factorizations of a matrix differ by GL_r (atg_11_2 §2 B). |
| `LinearAlgebra.FiniteFieldTransport` | Every finite field is a field on Fin q. |
| `LinearAlgebra.EffectiveFiniteExtension.Extension` | Explicit field embedding and linear coordinates for an extension of size `q ^ d`. |
| `LinearAlgebra.FiniteFieldFrobenius.frobenius` | Every element `x` of a field with `q` elements satisfies `x^q = x`; constructive port of `Algebra.FiniteField.Frobenius.frobenius`. |
| `LinearAlgebra.FiniteFieldBinomial.finite-field-binomial-vanishing` | In a field with `q` elements, `C(q,i)·1 = 0` for `0 < i < q`; instance of `Algebra.Polynomial.FiniteFieldBinomial.binomial-vanishing-roots` using `frobenius`. |
| `LinearAlgebra.FrobeniusEmbedding.embedded-fixed` | Every element in an embedded field of size `q` is fixed by the extension field's `q`-power map. |
| `LinearAlgebra.FieldIntegral.integral` | A commutative ring with inverses of nonzero elements has no zero divisors. |
| `LinearAlgebra.FrobeniusFixedField` | The q-power fixed points of a finite extension are exactly the embedded base field. |
| `LinearAlgebra.PrimeCharacteristic` | Characteristic data q = p^k, p·1 = 0 for an extension (explicit hypothesis). |
| `LinearAlgebra.FrobeniusAdditive` | x ↦ x^q is a ring endomorphism of K with Φ^d = id. |
| `LinearAlgebra.FrobeniusTrace` | The trace Σ_{i<d} x^(q^i): additivity, fixed values, polynomial of degree q^(d−1). |
| `LinearAlgebra.TraceSurjective` | The trace K → F is F-linear and surjective. |
| `LinearAlgebra.ArtinSchreier` | Additive Hilbert 90 with an explicit solution; fibres of Φ − id are F-cosets. |
| `Semilinear.Map` | Semilinear maps of free modules and their matrix representation. |
| `Semilinear.Matrix` | The matrix calculus of semilinear maps: composition, iteration, basis change, determinants. |
| `Semilinear.Tensor` | Tensor products and direct sums of semilinear maps; the block sum with its product law. |
| `Semilinear.Cocycle` | Finite cyclic descent is equivalent to the cocycle condition on the iterate matrix. |
| `Semilinear.CocycleF4` | An invertible matrix over 𝔽₄ whose semilinear map has no descent datum. |
| `Algebra.EuclideanMeasure` | Conditions on a Euclidean measure needed for Smith normal form. |
| `Algebra.SmithShape` | The shape of a Smith form over a commutative ring, independent of pivot search: divisibility, `Smith`, `Reduced`, `front`, `∥-sandwich`, `off-diagonal`, `chain`. Extracted from `Algebra.EuclideanSmith`, which re-exports it. |
| `Algebra.ChainSmith` | Smith normal form over a chain ring (for any a, b one divides the other; e.g. ℤ/pⁿ, F_q[t]/(tⁿ)) with decidable zero test: `min-mat` (a minimal entry divides all entries), `reduce` (clear row and column; the interior stays divisible by the pivot), `smith`. No gcd and no measure; recursion on matrix size. `Algebra.ChainSmithExample`: ℤ/8, the matrix [[2,4],[6,2]] has first pivot 2 and zero off-diagonal, by evaluation. Uniqueness of the pivots up to associates is `Algebra.SmithDivisors.associate`, which no longer assumes a Euclidean structure. |
| `Algebra.TruncatedSeriesSmith` | Smith normal form over K[X]/(Xⁿ) for any field K with decidable equality and inverses: `zero?ₜ` (zero mod Xⁿ iff the first n coefficients vanish), `totalₜ` from `Polynomial.TruncatedChain.total` (agda-polynomial-algebra), and `smith` as the `Algebra.ChainSmith` instance. Uniqueness of the pivots is `Algebra.SmithDivisors.associate`. |
| `Matrix.Selection` | Selecting rows or columns is multiplication by a 0/1 matrix (`select-rows`, `select-cols`, `select`); for an injective function the two selection matrices are one-sided inverse (`rowsAt-colsAt`). |
| `Matrix.SeriesExpansion` | Block expansion of a matrix over K[X]/(Xᴺ) to an (m·N) × (n·N) matrix over K, replacing each entry by its multiplication matrix `Polynomial.SeriesMatrix.tm`: `expand-mul` (expand (A·B) ≋ expand A · expand B), from `Polynomial.SeriesMatrix.product`, `Polynomial.FinSum.sum-nested` (agda-polynomial-algebra) and additivity of tm. `expand-I` (identity expands to identity), using `Matrix.IdentityBlocks` (diagonal, off-diagonal and block entries of `I`). |
| `Matrix.QuotientRelation` | Congruence of columns modulo the column space of a matrix, `Cong M v w` (v = w + M·z): `cong-refl`, `cong-sym`, `cong-trans`, `cong-resp`, `cong-left` (U·M, U·v, U·w), `cong-right`/`cong-right⁻` (M·V for invertible V), `cong-equivalent`, `cong-equivalent⁻` (for U·M·V ≋ B: congruence modulo M ⇔ congruence modulo B after applying U). So the quotient module Rᵐ/M·Rⁿ depends on M only up to equivalence. `cong-refl`, `cong-sym` make it an equivalence relation. Reference: Lang, Algebra, Ch. III §7. |
| `Matrix.QuotientDiagonal` | Congruence modulo a square diagonal matrix `diag d` is componentwise: `cong-diag`, `diag-cong` (v ≡ w mod diag d ⇔ ∀i ∃x, vᵢ = wᵢ + dᵢ·x), via `diag-apply`; `diagonal≋diag` (a matrix with zero off-diagonal is `diag` of its diagonal). So Rᵐ/diag(d)·Rᵐ is ⊕ R/(dᵢ). Reference: Lang, Algebra, Ch. III §7. |
| `Fin.SigmaSum` | `Σ (i : Fin m). Fin (f i)` is in bijection with `Fin (total m f)`, total = f 0 + … + f (m−1): `flatten`, `unflatten`, `unflatten-flatten`, `flatten-unflatten`. |
| `Matrix.QuotientRectangular` | `Matrix.QuotientDiagonal` for rectangular D : Matrix m n with zero off-diagonal: `cong-rect⇒`, `cong-rect⇐` (v ≡ w mod D ⇔ ∀i ∃x, vᵢ = wᵢ + dd(i)·x, with dd(i) = Dᵢᵢ for i < n and 0 otherwise), via `apply-in`, `apply-out` and `sum-point` (a sum with one possibly nonzero term). Reference: Lang, Algebra, Ch. III §7. |
| `Matrix.QuotientAlgebra` | Column algebra compatible with `Matrix.QuotientRelation.Cong`: `cong-add`, `cong-◇` (scaling by a ring element, with `mul-◇` and `◇-⊞`), `cong-≋` (equal columns are congruent), `cong-neg-inverse`. Makes Rᵐ/M·Rⁿ a module. Reference: Lang, Algebra, Ch. III §1. |
| `Matrix.ColumnConcat` | Horizontal concatenation `hcat A B` = [A \| B]: `hcat-mul` ((hcat A B)·z = A·(top z) + B·(bot z), from `Polynomial.FinSum.sum-split`), `cong-hcat⇒`/`cong-hcat⇐` (v ≡ w mod [A \| B] ⇔ v = w + A·z₁ + B·z₂ for some z₁, z₂), i.e. the quotient by the sum of the column spaces. Reference: Lang, Algebra, Ch. III §4. |
| `Matrix.Dependence` | Over a field with decidable equality and 1 ≠ 0, a matrix with more rows than columns has a nonzero x with Σᵢ xᵢ·Aᵢⱼ = 0 for all j (`dependent`; steps `zero-row`, `pivot`). Exchange step for invariance of dimension over a general field. Reference: Lang, Linear Algebra, Ch. V §3. |
| `Matrix.ExactBound` | Over a field with decidable equality and 1 ≠ 0, for F : a × b and G : b × c, if every row x with x·G = 0 is a combination of the rows of F (`Exact F G`), then b ≤ a + c (`exact-bound`). Only ker G ⊆ im F is assumed, not F·G = 0. Cases: `base` (c = 0, by `Matrix.Dependence.dependent`), `pivotStep` (eliminate a nonzero entry of the first column of G), and the zero-column case. This is the inequality dim B ≤ dim A + dim C for K^a → K^b → K^c exact in the middle. Reference: Lang, Linear Algebra, Ch. V §3. |
| `Algebra.TruncatedSeriesLength` | Coordinates on R^m/M·R^m for a matrix M (m × k) over R = K[X]/(Xⁿ), K a decidable field. With U·M·V = D the Smith form (`Algebra.TruncatedSeriesSmith.smith`) and dᵢ = Dᵢᵢ, `coord v (i,k)` = coefficient k of (U·v)ᵢ, indexed by `Index = Σ i. Fin (val dᵢ)`: `coord-⇒`, `coord-⇐` (v ≡ w mod M ⇔ equal coordinates), `coord-+` (additive), `coord-⊗` (K-homogeneous), `coord-onto` (every coordinate vector occurs). So the quotient is K-linearly isomorphic to K^Index, of dimension Σᵢ val dᵢ. `length` = Σᵢ val dᵢ and `index≃`: `Index` is in bijection with `Fin length` (`Fin.SigmaSum`). Reference: Lang, Algebra, Ch. III §7. |
| `Algebra.TruncatedSeriesMap` | Linearity of the coordinates of `Algebra.TruncatedSeriesLength` over finite sums: `coeff-Σ` (coefficients of a sum of series), `colsum`, `mul-colsum` (U·Σ = Σ U·), `coord-Σ` (coordinates of a sum of columns are the sums of the coordinates), `coordF` (coordinates indexed by `Fin (length M)`) with `coordF-⇒`, `coordF-⇐`, `coordF-onto`, `coordF-Σ`, and the Kronecker delta lemma `sumᴷ-δ`; `basis`, `expand-basis` (every column is congruent to Σ coordinate·basis column); `cong-map` (Φ·M₁ = M₂·Ψ sends congruent columns to congruent columns); `Fmat` (the K-matrix of the induced map) and `map-expand` (coordinates of Φ·v = coordinates of v times `Fmat`). |
| `Algebra.TruncatedSeriesLayer` | `layer`: for a short exact sequence of presented modules Q(MA) →Φ Q(MB) →Θ Q(MC) over R = K[X]/(Xⁿ), K a decidable field with 1 ≠ 0 (Φ·MA = MB·Ψ₁, Θ·MB = MC·Ψ₂, Θ onto, ker Θ ⊆ im Φ), dim_K B/XᵏB ≤ dim_K A/XᵏA + dim_K C/XᵏC, with the quotient mod Xᵏ presented by the rectangular matrix `aug k M` = [M \| Xᵏ·I]. Steps: `aug-⇒`/`aug-⇐` (congruence mod [M \| Xᵏ I] ⇔ v ≡ w + Xᵏu mod M), `pres-aug`, `lift-exact` (exactness mod Xᵏ by lifting Θ·v ≡ Xᵏu through Θ), `coordF-O`, then `Matrix.ExactBound.exact-bound`. The dimensions are `length` of the Smith coordinate system of `aug k M`; identification with Σ min(val dᵢ, k) is not yet proved. Reference: Lang, Algebra, Ch. III §4. |
| `Algebra.CoordinateSystem` | Coordinate systems on the quotient of any type V with a sum, a zero and an action of a decidable field K (only O ⊞ O ≋ O is assumed): a `Sys rel ℓ` is a K-linear isomorphism from V / `rel` onto K^ℓ. `expand`: every v is related to Σₛ coordₛ(v)·bₛ. `dimension-mono`: if rel₁ ⊆ rel₂ then ℓ₂ ≤ ℓ₁. `dimension-unique`: systems for the same relation have the same length. Proof: `Matrix.ExactBound.exact-bound` for K^ℓ₁ → K^ℓ₂ → 0. Reference: Lang, Linear Algebra, Ch. V §3. |
| `Algebra.CoordinateDimension` | `Algebra.CoordinateSystem` for V = Col m, the columns over R = K[X]/(Xⁿ): `Sys`, `dimension-≤`, `dimension-unique`. |
| `Algebra.DiagonalSys` | Coordinates for a relation of diagonal type over R = K[X]/(Xⁿ): if `rel v w ⇔ ∀i ∃z, (U·v)ᵢ = (U·w)ᵢ + gᵢ·z` for an invertible U, then `sys` is a `Algebra.CoordinateDimension.Sys` of length Σᵢ val gᵢ, with coordinates the first val gᵢ coefficients of (U·v)ᵢ. The construction of `Algebra.TruncatedSeriesLength` with the Smith form replaced by arbitrary generators gᵢ. Reference: Lang, Algebra, Ch. III §7. |
| `Algebra.TruncatedSeriesLayerLength` | `length-aug`: for M with Smith form U·M·V = D over K[X]/(Xⁿ), the length of the coordinate system of [M | Xᵏ I] is Σᵢ min(val dᵢ, k). Congruence modulo [M | Xᵏ I] is componentwise modulo X^min(val dᵢ, k) after U (`Polynomial.TruncatedQuotient.ideal-sum⇒/⇐`); `Algebra.DiagonalSys.sys` gives a coordinate system of that length; `Algebra.CoordinateDimension.dimension-unique` identifies it with the Smith coordinates of [M | Xᵏ I]. `coordSys A`: the Smith coordinates of any A form a `Sys`. Reference: Lang, Algebra, Ch. III §7. |
| `Algebra.TruncatedPolynomialSmithExample` | Relative position of a lattice pair over R = F₂[t]/(t³): R as an 8-element table ring (laws decided by evaluation), the chain-ring Smith form of M = [[t, t²], [0, t]] has pivots t, t and zero off-diagonal entry, by evaluation. Existence by algorithm; uniqueness of exponents and the link to quotient length are not proved. |
| `Algebra.EuclideanSmith` | Smith normal form over an effective Euclidean domain. |
| `Algebra.SmithDivisors` | Determinantal divisors; uniqueness of the invariant factors. |
| `Algebra.SmithPresentation` | Divisors as invariants of a module presentation. |
| `Algebra.EuclideanSmithNormal` | Normalizing the pivots by units against a chosen predicate. |
| `Integer.SmithPositive` | The integer Smith form with positive pivots, from the generic algorithm. |
| `Algebra.PolynomialEuclidean` | F[X] as an effective Euclidean domain; Smith form over it. |
| `Algebra.PolynomialSmithExample` | The Smith form of [[X, 1], [X², X]] over 𝔽₂. |
| `Algebra.F4` | The field 𝔽₄ on Fin 4, with its laws decided by evaluation. |
| `Integer.EuclideanInstance` | ℤ as an effective Euclidean domain; the integer Smith form as an instance. |
| `Integer.EuclideanSmithExample` | The Smith form of [[2, 4], [6, 8]] from the generic algorithm. |
| `Matrix.RingOperations` | Elementary row and column pairs over a commutative ring. |
| `LinearAlgebra.ArtinSchreierF4` | Executable regression for 𝔽₂ ⊂ 𝔽₄: Tr 1 = 0, Tr ω = 1, matrices D and T, solutions of x² + x = 1. |
| `LinearAlgebra.ArtinSchreierMatrix` | Artin–Schreier exactness for the coordinate matrices of Φ − id and Tr. |
| `LinearAlgebra.FiniteImageBound.fixed-image-equivalence` | An injection from `Fin q` onto a decidable predicate subset, given a distinct-root bound of `q`. |
| `LinearAlgebra.FiniteTrace` |  |
| `LinearAlgebra.FixedField` | Compare fixed scalars by their underlying values. Equality of evidence |
| `LinearAlgebra.FlagTable` | Nonnegativity of the two-flag table over a finite field 𝔽_q. |
| `LinearAlgebra.FrobeniusCore` | The σ-stable core of a row space, for a ring endomorphism σ of 𝔽_q with σ^(f+1) = id |
| `LinearAlgebra.FrobeniusLeg` | The leg of a row space under an entrywise map σ (e.g. a Frobenius x ↦ x^p of 𝔽_q): |
| `LinearAlgebra.GaussianBinomial` | Counting reduced echelon matrices: the Gaussian-binomial recursion and #Gr(r, n) · \|GL_r\| = ∏_{i<r}(qⁿ − qⁱ). |
| `LinearAlgebra.GeneralLinear` | The general linear group over 𝔽_q: invertible matrices, their enumeration and cardinality (atg_11_2 §2 A). |
| `LinearAlgebra.Grassmann` |  |
| `LinearAlgebra.HidingCertificate` | Factorization certificates for witness hiding by constrained coins. |
| `LinearAlgebra.HidingCertificateF2` | A one-time pad with a parity constraint on the coins. |
| `LinearAlgebra.HypergraphDimension` | Ranks of the boundary maps of a hypergraph product over any finite field. |
| `LinearAlgebra.ImageCount` | Fibres and images of linear maps over a finite field; Sylvester's rank |
| `LinearAlgebra.InnerDimension` | An identity matrix factors only through an inner dimension at least its size. |
| `LinearAlgebra.IntersectionRank` | Intersection dimensions over a finite field in terms of the computed rank. |
| `LinearAlgebra.KernelBasis` | Kernel generators and coordinates of a matrix as matrices. |
| `LinearAlgebra.KernelCoordinates` | Matrices whose rows lie in a kernel, in kernel coordinates. |
| `LinearAlgebra.KernelCount` | The number of solutions of Hx = 0 over a finite field: q^(n − rank). |
| `LinearAlgebra.KernelDimension` | The nullity of H is the dimension r of any parametrization of its kernel |
| `LinearAlgebra.KernelEquality` | Over a finite field, nested kernels of equal dimension are equal (`kernel-⊇`): |
| `LinearAlgebra.KernelFactor` | Vectors annihilated by H factor through the kernel basis of H. |
| `LinearAlgebra.KernelRowCount` | Matrices with rows in a kernel: counted by their kernel coordinates. |
| `LinearAlgebra.KroneckerRank` | rank (A ⊗ B) = rank A · rank B over a finite field 𝔽_q. |
| `LinearAlgebra.LevelTriangular` | Block-triangular injectivity. Index the rows and columns of a square matrix M by the same finite set and give each |
| `LinearAlgebra.LevelTriangularPower` | Kronecker products and powers of level-triangular matrices with injective diagonal blocks. |
| `LinearAlgebra.LevelTriangularTensor` | Tensor products of level-triangular matrices (the bounded form of `LinearAlgebra.LevelTriangular`). |
| `LinearAlgebra.LogicalSupport` |  |
| `LinearAlgebra.MatrixVec` | Square matrices as vectors of rows (the enumerated carrier of `Probability.Finite.vectors`), with conjugation as a |
| `LinearAlgebra.MinorRank` | The rank of a matrix over a finite field is its determinantal rank, with minors taken at arbitrary index functions. |
| `LinearAlgebra.NonzeroVectors` | Sums over the nonzero vectors of 𝔽_qⁿ: Σ_v g v = g 0 + Σ_{v ≠ 0} g v. |
| `LinearAlgebra.ObservationCalculus` | Laws of linear observations over 𝔽_q in rank form. |
| `LinearAlgebra.OrbitBasis` | Columns of the orbit matrix are indexed by field elements. |
| `LinearAlgebra.PairingData` | One-variable duality data and its tensor product. |
| `LinearAlgebra.PowerFootprint` | Footprint injectivity for Kronecker powers (any number k of variables). |
| `LinearAlgebra.PowerFootprintRank` | Exact rank of the k-variable jet map, for any degree bound K and jet order N (no K ≤ s·N assumption). |
| `LinearAlgebra.PresentationEquality` | Equality certificates for kernel presentations of subspaces and linear relations. |
| `LinearAlgebra.QuotientOperator` | The operator induced on a quotient (atg_11 §3.4, §7 Case A). |
| `LinearAlgebra.QuotientPresentation` | Quotient coordinates for W = ker A (atg_11_2 §1 Case A). |
| `LinearAlgebra.RankCertificate` | Independently checkable rank certificates over a finite field. |
| `LinearAlgebra.RankCount` | The number of matrices of a given rank over 𝔽_q: the row recursion. |
| `LinearAlgebra.RankCountClosed` | The number of matrices of a given rank over 𝔽_q, in closed form. |
| `LinearAlgebra.RankCountFull` | Counts of full-rank matrices and of invertible matrices over 𝔽_q. |
| `LinearAlgebra.RankMinors` | Rank and minors over a finite field. |
| `LinearAlgebra.RankMono` | Rank does not increase under row combinations, over a finite field. |
| `LinearAlgebra.RankPreimage` | Relative rank through kernel generators, over a finite field 𝔽_q. |
| `LinearAlgebra.RankReindex` | Reading a matrix along functions of rows and columns does not raise its rank (`rank-reindex-≤`, `rank-reindex-cols`). |
| `LinearAlgebra.RankRelative` | Relative dimension of row spaces over a finite field 𝔽_q: |
| `LinearAlgebra.RankSemicontinuity` | Semicontinuity under specialization to a finite field, in terms of the computed rank. |
| `LinearAlgebra.RankStep` | Appending one row changes rank by zero or one. |
| `LinearAlgebra.RankStrict` | Strict monotonicity of counting over Row n. |
| `LinearAlgebra.RankSubmodular` | Submodularity of rank over a finite field 𝔽_q (in nullity form): |
| `LinearAlgebra.RankSubspace` | Row-space containment over a finite field, measured by rank: |
| `LinearAlgebra.RankSum` | Subadditivity of rank over a finite field 𝔽_q. |
| `LinearAlgebra.RankTranspose` | Rank factorization and rank of the transpose over a finite field. |
| `LinearAlgebra.ReducedEchelon` | Reduced echelon matrices and the uniqueness of the reduced echelon form. |
| `LinearAlgebra.Reindex` | Reindexing a matrix along a bijection of index sets (atg_11_2 §2 E). |
| `LinearAlgebra.RestrictedKronecker` | Rank of a restricted Kronecker-type term over a finite field 𝔽_q. |
| `LinearAlgebra.RowBasis` | Rank factorization over a finite field 𝔽_q. |
| `LinearAlgebra.SolutionCount` | The number of solutions of M·x = b over a finite field. |
| `LinearAlgebra.SquareInverse` | Over a commutative ring a one-sided inverse of a square matrix is two-sided:  B·A = I ⇒ A·B = I. |
| `LinearAlgebra.SquareZero` | Square-zero matrices of a given rank with a given vector in the kernel, and their invariance under conjugation. |
| `LinearAlgebra.SquareZeroCount` | The number of square-zero matrices of rank L (atg_11 §6, N_{M,L}): the bijection with pairs (E, W). |
| `LinearAlgebra.SquareZeroExists` | A square-zero matrix of rank L exists in dimension n = L + (L + H). |
| `LinearAlgebra.SquareZeroFormula` | The number of square-zero matrices of rank L over 𝔽_q (atg_11 §6): N_{M,L}(q)·∏_{i<L}(q^L − q^i) = ∏_{i<L}(q^M − q^i)·∏_{i<L}(q^{M−L} − q^i). |
| `LinearAlgebra.SquareZeroGroupOrder` | The group-order form of the square-zero count (atg_11 §6, N_{M,L}(q)):  for M = 2L + H, |
| `LinearAlgebra.SquareZeroKernelBound` | Random-kernel bound for square-zero matrices (atg_11 §6), in counting form. |
| `LinearAlgebra.SquareZeroKernelCount` | For a square-zero M × M matrix X of rank L, the number of nonzero vectors in ker X is q^{M−L} − 1; for any other X it |
| `LinearAlgebra.SquareZeroKernelProbability` | Rational form of the random-kernel bound (atg_11 §6). |
| `LinearAlgebra.SquareZeroKernelWeight` | The random-kernel bound with Bd = the nonzero vectors of Hamming weight ≤ t (atg_11 §6). |
| `LinearAlgebra.SquareZeroNonempty` | The set S of square-zero matrices of rank L is nonempty when 2L ≤ M, so uniform sampling on S is defined (atg_11 §6). |
| `LinearAlgebra.SquareZeroSymmetry` | Conjugation-invariance of the number of square-zero matrices of rank L that kill a vector. |
| `LinearAlgebra.TensorDuality` | Equality half of the multiplicity-code duality, any number n of variables (Kronecker powers). |
| `LinearAlgebra.TensorKernel` | The common kernel {C \| A·C = 0, C·B = 0} is parametrized by |
| `LinearAlgebra.TensorKernelNullity` | Nullity of the stacked map C ↦ (A·C, C·B). |
| `LinearAlgebra.TensorPairing` | Tensor products of factorised Hankel-type pairings. |
| `LinearAlgebra.ThreeFlagCounterexample` | Regression: three flags have no nonnegative joint table. |
| `LinearAlgebra.ThreeLinesF2` | Regression: three distinct lines in 𝔽₂², A = ⟨(1,0)⟩, B = ⟨(0,1)⟩, C = ⟨(1,1)⟩. |
| `LinearAlgebra.ThreeSubspaceDefect` |  |
| `LinearAlgebra.TraceDual` | Interpolation expresses the identity as a sum of translated traces. |
| `LinearAlgebra.TraceGram` |  |
| `LinearAlgebra.Transitive` | Invertible matrices act transitively on nonzero vectors. |
| `LinearAlgebra.UnitTriangularInverse` | A triangular matrix whose diagonal entries are units has a right inverse, over a commutative ring. |
| `LinearAlgebra.WeightCount` | The number of vectors of Hamming weight w in 𝔽_qⁿ is C(n, w)·(q−1)^w. |
| `LinearAlgebra.ReducedEchelon.Enumeration` | An enumeration of the reduced echelon shapes `Shape.RREF`, each element listed exactly once. |
| `LinearAlgebra.ReducedEchelon.Existence` | Every finite family of rows over a discrete field has a reduced echelon |
| `LinearAlgebra.ReducedEchelon.Finite` |  |
| `LinearAlgebra.ReducedEchelon.Rows` | Right inverse and rank of a reduced echelon matrix. |
| `LinearAlgebra.ReducedEchelon.Search` | Finding the reduced echelon matrix of a row space inside the enumeration `Enumeration.all`. |
| `LinearAlgebra.ReducedEchelon.Shape` | The type of k × n reduced echelon matrices with entries in A, built by |
| `LinearAlgebra.ReducedEchelon.Transport` | Canonical forms omit zero rows and use the rightmost pivot convention. |

### Matrix

| Module | Summary |
|---|---|
| `Matrix.Resultant` | Resultant with a monic polynomial, as the norm in R[X]/(f). |
| `Matrix.Companion` | The companion matrix of a monic polynomial and f(C) = 0. |
| `Matrix.HankelRank` | Hankel matrices of a matrix-generated sequence have rank at most n. |
| `Matrix.HadamardField` | Orthogonal projection coefficients over ordered discrete fields, and |
| `Matrix.Hadamard` | Hadamard's inequality for Gram determinants over ordered commutative |
| `Matrix.GramDeterminant` | The Gram determinant as a sum of squared minors. |
| `Matrix.UltrametricBound` | Ultrametric bounds for matrix–vector products. |
| `Matrix.DivisibilityBudget` | Divisibility budgets for matrix products. |
| `Matrix.KrylovPrefix` | Finite-prefix certification of recurrences for matrix-generated sequences. |
| `Matrix.KrylovSequence` | Scalar sequences generated by a matrix, and their recurrences. |
| `Matrix.Krylov` | The minimal annihilating polynomial of a vector under a matrix. |
| `Matrix.Determinant.Two` | The determinant of a 2 × 2 matrix: det M = M₀₀ M₁₁ − M₀₁ M₁₀. |
| `Matrix.Adjugate` | Cofactors and the adjugate over a commutative ring. |
| `Matrix.Block` | Elementary operations on two rows (or columns) p ≠ q of a matrix, |
| `Matrix.CauchyBinet` | The Cauchy–Binet formula. |
| `Matrix.CayleyHamilton` | The Cayley–Hamilton theorem over a commutative ring. |
| `Matrix.Compound` | Minors and compound matrices over a commutative ring. |
| `Matrix.Corner` | Block matrices with a 1×1 corner, and the sweeps that clear the first |
| `Matrix.Determinant` | Determinants over a commutative ring: alternation, the product formula |
| `Matrix.Equivalence` | Invertible matrices and certified equivalence U·A·V = B. |
| `Matrix.Evaluation` | Evaluating polynomials at a square matrix. |
| `Matrix.FixedRankFamily` | Fixed-rank families and their specialization (report degen_semicontinu, T3, in minor form). |
| `Matrix.Frobenius` | Squared Frobenius norm for real scalars. No conjugation. |
| `Matrix.IntersectionSemicontinuity` | Intersection dimensions are upper semicontinuous under specialization, in the language of minors |
| `Matrix.Kronecker` | Kronecker products of matrices over a commutative semiring. |
| `Matrix.KroneckerVec` | Column vectorization and Roth's column lemma. |
| `Matrix.MinorLifting` | Minors lift along ring homomorphisms (rank is lower semicontinuous under specialization). |
| `Matrix.Compound.BaseChange` | Compound matrices commute with ring homomorphisms. |
| `Matrix.Determinant.Block` | Row shears and the first-column block expansion of determinants. |
| `Matrix.Determinant.Hom` | Determinants commute with ring homomorphisms: f(det A) = det(f ∘ A). |
| `Matrix.Determinant.Sign` | The sign of a word over Fin m and sorting alternating functions. |
| `Matrix.Determinant.Transpose` | det(Aᵀ) = det A over a commutative ring (`det-transpose`). |
| `Matrix.Determinant.Triangular` | Determinants of triangular matrices. |

### Ring

| Module | Summary |
|---|---|
| `Ring.FiniteTable` | Commutative rings on Fin n given by operation tables. |
| `Ring.IntegerSolver` | A ring solver for an arbitrary commutative ring R, with integer |

### Tensor

| Module | Summary |
|---|---|
| `Tensor.Amplification` |  |
| `Tensor.Cancellation` | Constructive cancellation under explicit good-power closure. |
| `Tensor.CancellationBounds` | Finite witnesses for cancellation. No order closure or spectrum is assumed. |
| `Tensor.Catalyst` | Use the same auxiliary element at each step. This applies to |
| `Tensor.Coefficients` | Coefficient laws needed for polynomial tensor certificates. |
| `Tensor.CutLowerBound` | Lower bound on the flattening rank across a cut from an identity subblock. |
| `Tensor.CutRank` | Rank certificates across a cut ds \| es of a tensor of shape ds ++ es. |
| `Tensor.Decomposition` |  |
| `Tensor.Degeneration` |  |
| `Tensor.DegenerationZero` |  |
| `Tensor.EqualityRank` | Rank of the "same class" tensor. For π : Index ds → Fin n and |
| `Tensor.Extraction` | Split the coefficient product at the first leg. Its exponent is |
| `Tensor.Finite` | Finite tensors over a commutative semiring and their local action. |
| `Tensor.Formula` | Indices count binary additions and multiplications, including the |
| `Tensor.Grid` | A difference between an interior coordinate and the boundary has |
| `Tensor.Index` | Shapes and dependent indices of finite tensors; independent of the coefficients. |
| `Tensor.Legwise` | Legwise operations on shapes and tensors; `pairIx` pairs two indices leg by leg and is inverse to `unpair`; `kron-pairIx`: the entry of a Kronecker product at a paired index is the product of the entries. |
| `Tensor.Naturality` | Naturality of the local action under coefficient homomorphisms. |
| `Tensor.Overhead` | A finite good power for every rational tolerance 1/q. |
| `Tensor.PartialEqualityRank` | Rank of a partial same-class indicator. Labels are partial: π : Index ds → Maybe (Fin n), |
| `Tensor.Product` | Tensor product of finite tensors (shape concatenation) and its |
| `Tensor.Restriction` | Witness-carrying tensor restriction S ≥ T: a family of matrices As with |
| `Tensor.RestrictionProduct` | `restricts-map₂`: an operation on two tensors that commutes with the action of matrices preserves restriction in both arguments. |
| `Tensor.Reindex` | `restricts-pull`: pulling a tensor back along one function per leg is a restriction, given by the matrices of the functions. `Legs` lists one function per leg; `restricts-along`: if T is S read along these functions, S restricts to T. Functions per leg compose (`at-id`, `at-∘`). |
| `Tensor.Rank` | Decompositions into r pure tensors under restriction (`exact-restricts`), Kronecker product (`exact-kron`) and semiring homomorphisms (`exact-map`). |
| `Tensor.Bilinear` | Tensors with three legs are bilinear maps. Restriction is reduction of bilinear maps by linear maps (`restricts⇒reduces`, `reduces⇒restricts`), and rank ≤ r is a bilinear algorithm with r products (`exact⇒algorithm`, `algorithm⇒exact`). |
| `Tensor.MatrixMultiplication` | The tensor ⟨n,m,p⟩: its bilinear map is the matrix product (`mul-mm`); rank ⟨n,n,n⟩ ≤ r gives rank ⟨nᵏ,nᵏ,nᵏ⟩ ≤ rᵏ (`mm-power`). |
| `Tensor.Strassen` | rank ⟨2ᵏ,2ᵏ,2ᵏ⟩ ≤ 7ᵏ over any commutative ring (`strassen-power`). |
| `Tensor.Schonhage` | TauCeti.CoordTensor.hasBorderDecomposition_mmRect_add_mmRect, |
| `Tensor.Simultaneous` | Schönhage's grid. The zero output is the scalar product. Other |
| `Tensor.Tagged` | The two axes enumerate finite supports. A grade can be a tuple |
| `Tensor.Zero` |  |

### Certificate

| Module | Summary |
|---|---|
| `Certificate.IntervalSum` | Enclosures of signed linear combinations, and a checker. |


### Combinatorics

| Module | Summary |
|---|---|
| `Combinatorics.InvolutionSum` | Sums over Fin n split by an involution, and diagonal/off-diagonal splits. |

| `Algebra.UniformizerValuation` | π-adic valuation over a supplied uniformizer: `factorize` (x = πᵉu, π ∤ u, by repeated exact division), `exponent-unique`, `divides⇒≤`/`≤⇒divides`, `valuation-mul`, `valuation-dvd`, `valuation-ultrametric`. |
| `Algebra.UniformizerValuationInteger` | `ℤ-uniformizer`: ℤ at a prime p, ν = ∣·∣; agrees with `NumberTheory.IntegerValuation`. |
| `Algebra.UniformizerValuationPolynomial` | `X-uniformizer`: F[X] at X (X ∣ p ⟺ p(0) = 0), ν = 1 + degree. |
| `Algebra.SmithLocalExponents` | π-adic exponents of Smith pivots: `exponent-assoc` (associates), `factor-chain`, `exponent-monotone` (e₀ ≤ e₁ ≤ …), `valuation-prefix` (v of the k-th determinantal divisor = Σ eᵢ), `exponent-sum-unique` (partial exponent sums agree for any two Smith forms). |
| `Algebra.SmithLocalLength` | `local-length-presentation`: two presentations of one module (each factoring through the other, possibly with different row counts) have equal partial sums of local Smith exponents. |
| `Algebra.EuclideanUniformizer` | `irreducible-uniformizer`: every irreducible element of an effective Euclidean domain (no zero divisors, measure axioms) is a uniformizer; `prime-irreducible` derives primality from the Bézout certificate. Covers ℤ at any prime and F[X] at any irreducible polynomial. |
| `Freyd.SplitExact` | `split`: a short exact sequence of Freyd presentations that is exact at B, has i monic and a section s (p∘s = id) has a retraction r with r∘i = id and i∘r ⊕ s∘p = id, so B ≅ A ⊕ C. Includes the additive structure (`_⊕_`, `neg`, bilinearity of `_∘_`) modulo relations. |
| `Algebra.SubmoduleLength` | `stack-length-le`: the local length of a submodule N = ⟨rows of G⟩ of coker A is nonnegative: exponent sums of the quotient presentation [A ; G] are at most those of A. |
| `Matrix.Concat` | Matrices one above the other (`vcat`) or side by side (`hcat`), over any set of entries: the blocks (`vcat-top`, `vcat-bottom`, `hcat-left`, `hcat-right`), case analysis on rows (`vcat-elim`), the interchange law (`interchange`) and transposition (`vcat-transpose`). Both are `Data.Vec.Functional._++_`. |
| `Matrix.BlockCat` | Block matrices by concatenation (`vcat`, `hcat`) with the three product rules `vcat-·`, `·-hcat`, `hcat-vcat`. |
| `Freyd.ExtGroup` | Ext¹(C, A) as Mat(rel C × gen A) modulo {ρC·U + V·ρA}: `~` is an equivalence (`~-refl`, `~-sym`, `~-trans`), compatible with the Baer sum (`⊞-~`), with inverses (`⊞-neg-~`). |
| `Freyd.ExtObject` | The extension presentation `ext φ` of C by A (relations [[ρA,0],[φ,ρC]]) with maps `i`, `p`, `p∘i ≈ 0`, and for φ ≋ 0 a section `s` with `p∘s ≈ id`. |
| `Freyd.ExtExact` | For ρC left-injective: `blk` (H·ρ(B_φ) = [H₁ρA + H₂φ \| H₂ρC]), `monic` (A → B_φ), `exact` (exactness at B_φ), and `trivial-splits` (φ = 0 gives B_0 ≅ A ⊕ C via `Freyd.SplitExact.split`), `splits⇒trivial` (a section of p forces φ ~ 0 in `Freyd.ExtGroup`), `trivial⇒section` (φ ~ 0 gives a section): B_φ splits over C iff φ ~ 0. |
| `Fin.InjectiveSum` | `initial-sum-≤`: for e nondecreasing and f : Fin n → Fin N injective, Σ_{j<n} e j ≤ Σᵤ e (f u). Pigeonhole step of the generator bound. |
| `Algebra.StackedMinorBound` | `scaled-minor-divides`: rows Mᵣ = sᵣ·Cᵣ with π^{ê r} ∣ sᵣ give π^E ∣ every n × n minor; `all-selections` (repeated rows vanish); instance `minor-divides` for [G ; diag d]. |
| `Algebra.SubmoduleLengthUpper` | `stack-exponents-≥`: a Smith form of [G ; diag d] has pivot-exponent sum ≥ E. With `Algebra.SubmoduleLength`, len N ≤ sum of the k largest exponents for diagonal presentations. |
| `Fin.ExponentSums` | `Σ-add` (Σ over Fin (m+k) = head + tail), `shift-sum` (zeros-first sequence sums to the m smallest exponents). `Algebra.SubmoduleLengthUpper.stack-exponents-≥′`: S e m ≤ exponent sum of [G ; diag d] when n = m + k. |
| `Algebra.SubmoduleLengthWitness` | `witness-exact`: for D = diag d (v(dₐ) = eₐ, e nondecreasing, n = m + k) and G = the last k unit rows, the exponent sum of any Smith form of [G ; D] equals e₀ + … + e_{m−1}. The generator bound of `SubmoduleLengthUpper` is attained, so max len of a k-generated submodule = sum of the k largest exponents (diagonal presentations). |
| `Algebra.SmithEntries` | `smith-entry`: a Smith form has entries Aᵢⱼ = factor(i)·[i = j]. |
| `Algebra.SubmoduleLengthRectangular` | `stack-exponents-≥-rect`: for a rectangular Smith form D (n ≤ m rows) with π^{eᵢ} ∣ pivot i, e nondecreasing, a Smith form of [G ; D] has exponent sum over its first n pivots ≥ e₀+…+e_{n−k−1}. |
| `Matrix.BlockSum` | A ⊕ B = [[A,0],[0,B]] for blocks of any shape over a semiring: `⊕-·`, `⊕-I`, `⊕-zip`, `assoc`, `unitˡ`, `unitʳ`, `tensor`. Biproduct: `vcat-unique`, `hcat-unique`. |
| `Matrix.Resize` | Renaming along an equality of sizes is a functor (`rename-refl`, `rename-trans`); hence `Coherence.triangle` and `Coherence.pentagon` for a tensor product of matrices. |
| `Matrix.Distributive` | `Sum`, `Product`: the coherence laws for ⊕ and ⊗. `distribʳ`: (A ⊕ B) ⊗ C = (A ⊗ C) ⊕ (B ⊗ C), up to renaming of indices. |
| `Matrix.BlockDiagonal` | The case of square blocks, `bd P Q` = [[P,0],[0,Q]]: `bd-vcat`, `bd-bd`, `bd-I`, `bd-invertible`. `Matrix.Equivalence.eq-sym`: equivalence is symmetric. |
| `Matrix.DeterminantReindex` | `det-reindex`: for injective σ, det (M ∘ (σ × σ)) = det M, via the permutation matrix Pσ i j = I (σ i) j and Pσ·Qσ = I; no sign of σ is computed. `det-cast`: casting the index type along a size equality leaves the determinant unchanged. |
| `Matrix.DeterminantBlockDiagonal` | `det-bd`: det (bd P Q) = det P · det Q, from `bd P Q = bd P I · bd I Q`; `det-bd-left` (identity block first, by induction with `det-block`), `det-bd-right`, and `det-bd-swap`: det (bd P Q) = det (bd Q P) across the distinct index types Fin (k+m) and Fin (m+k), by `det-reindex` on the block exchange `swapIx` and `det-cast`. |
| `Matrix.KroneckerDeterminant`, `Matrix.KroneckerDeterminantExample` | `det-⊗`: det (A ⊗ B) = det A ^ n · det B ^ m for A : m × m, B : n × n. `kron-I-split` (I_{1+m} ⊗ B = bd B (I_m ⊗ B)), `det-I⊗` (det (I_m ⊗ B) = det B ^ m), `shuffle` with `shuffle-inv`/`shuffle-injective` (the perfect shuffle combine i k ↦ combine k i) and `det-⊗I` (det (A ⊗ I) = det (I ⊗ A)). Example: two 2 × 2 integer matrices, determinant 4 by evaluation. Requested by agda-tensor-geometry for atg_16 P1.6. |
| `Matrix.Trace` | `tr M = Σ_i M i i` over a commutative semiring, with `tr-cyclic`: tr (A · B) = tr (B · A) for rectangular A : m × n and B : n × m (the two products have different sizes), proved by the double-sum exchange `∑-comm` and commutativity of coefficients; `tr-rotate` for triple products, `tr-transpose`, `tr-cong`. `Matrix.Kronecker` now re-exports `tr` instead of defining it, and keeps `trace`: tr (A ⊗ B) = tr A · tr B. Mathlib counterpart `Matrix.trace_mul_comm`. |
| `Algebra.SubmoduleLengthGeneral` | `stack-exponents-≥-general`: for any presentation A (n ≤ m rows) with Smith form exponents bounded below by a nondecreasing e, a Smith form of [G ; A] has exponent sum ≥ e₀+…+e_{n−k−1}; hence len N ≤ the sum of the k largest exponents for N generated by k rows. `stack-equivalent`: [G ; A] ~ [G·V ; D]. |
| `Algebra.SmithExponentSequence` | `exps`: the exponents of a full-rank Smith form as a nondecreasing sequence ℕ → ℕ, with `exps-mono`, `exps-divides`, `vsum-exps`; `factor-past` (no pivots past the column count), `factor-chain-≤`. |
| `Algebra.SubmoduleLengthAttained` | For A with n = j + k ≤ m columns and nonzero pivots: `length-≤` (len N ≤ `top`, the sum of the k largest exponents, for every k-generated submodule N of coker A) and `length-attained` (equality for `generators` = last k unit rows · V⁻¹). `stack-full`: adding relations preserves full rank. |
| `Algebra.SubmoduleLengthAttainedExample` | A = [[2,4],[6,8]] at p = 2, k = 1: the bound is 2 and the constructed generator leaves a quotient of length 1. |
| `LinearAlgebra.FrobeniusDescentSpan` | `annihilator-trivial`: a row λ with λ·trow d w = 0 for all w is 0 (Artin independence of the σᵗ). The fixed vectors of a cocycle span Kⁿ in the dual sense; first step of matrix Hilbert 90. |
| `LinearAlgebra.DiagonalNullity`, `LinearAlgebra.DiagonalNullityExample` | `diagonal-nullity`: the nullity of diag d over a finite field is the number of zero entries, given an injective enumeration `pos` of the vanishing positions with `locate` deciding, for each position, whether it is enumerated or carries a nonzero entry. Proof by supplying the kernel parametrization (unit vectors at those positions) to `LinearAlgebra.KernelDimension.kernel-nullity`; no kernel elements are counted. With `Arithmetic.PrimeDefect` (agda-tensor-geometry) this gives the base-change count: a Smith form reduced mod p drops rank by #{i : p ∣ dᵢ}, the length of Tor₁(coker D, 𝔽_p). Example: diag(1, 0) over 𝔽₂ has nullity 1. |
| `LinearAlgebra.FrobeniusDescentBasis` | `fixed-basis`: matrix Hilbert 90 over 𝔽_q for σ of exact order d: a cocycle A with F_A^d = id has a nonsingular C with A·σ(C) = C (fixed columns). Rank argument via `full-row-rank`, `rank≥⇒minor`. |
| `LinearAlgebra.FrobeniusDescentReconstruct` | `reconstruct-cocycle`: with A·σ(C) = C, det C ≠ 0 and a trace-dual pair (b, c), every vector v satisfies vₖ = Σⱼ bⱼ·(trow d (cⱼ·v))ₖ. `preimage`: a nonsingular matrix has right preimages (adjugate). |
| `LinearAlgebra.FrobeniusDescentCocycleExact` | `descent`: for σ of exact order d and any n × n cocycle A with F_A^d = id, a nonsingular C with A·σ(C) = C exists, and every vector is a K-combination vₖ = Σⱼ bⱼ·(trow d (cⱼ·v))ₖ of F_A-fixed traces (trace-dual pair constructed). Constructive cyclic semilinear descent for general cocycles; multiplicative Hilbert 90 in matrix form over 𝔽_q. |

| [`Matrix.Commutation`](../src/Matrix/Commutation.agda) | The commutation (perfect shuffle) matrix σ_{m,n} (combine i j) (combine j′ i′) = I i i′ * I j j′ (`σ-entry`), with `σ-σ`: σ_{m,n} · σ_{n,m} ≋ I, and `naturality`: σ_{p,m} · (A ⊗ B) ≋ (B ⊗ A) · σ_{q,n} — the symmetry of the Kronecker product as a monoidal structure, natural in both arguments. Over any commutative semiring, proved entrywise from `Matrix.Kronecker.entry`, `sum-combine`, `sum-product` and `delta-left`/`delta-right`. Source: Horn–Johnson, *Topics in Matrix Analysis*, §4.3 (commutation matrix K_{m,n}, K_{p,m}(A ⊗ B) = (B ⊗ A)K_{q,n}); Mathlib `Matrix.kroneckerComm`. |
| [`Matrix.TracePairing`](../src/Matrix/TracePairing.agda) | The trace pairing ⟨A, B⟩ = tr (A · B): symmetric (`⟨⟩-sym`, from `tr-cyclic`, rectangular factors allowed), associative (`⟨⟩-assoc`: ⟨A·B, C⟩ ≈ ⟨A, B·C⟩, the Frobenius condition), and nondegenerate (`⟨⟩-unit`: ⟨A, unit j i⟩ ≈ A i j, hence `nondegenerate`: ⟨A, B⟩ ≈ 0 for all B implies A ≋ O). Over a commutative semiring. This is the Frobenius form ATG actually has; a nondegenerate pairing with no compatible multiplication, such as the jet pairing of `Arithmetic.MultiplicityBoxDuality`, is a dual pair and not a Frobenius algebra. Source: Lam, *A First Course in Noncommutative Rings*, §16. |

### Number theory (from agda-math)

| Module | Summary |
|---|---|
| `NumberTheory.EisensteinDivision` (+ examples) | Division with small remainder in the Eisenstein integers ℤ[ω]. ω² = −ω − 1, N(a + bω) = a² − ab + b².  For b with N(b) = n > 0 and any a there are q, r with a = q b + r and 4 N(r) ≤ 3 N(b), hence N(r) < N(b): ℤ[ω] is Euclidean. Construction as for ℤ[i] (NumberTheory.GaussianDivision): write a · conj b = u + v ω and round u/n, v/n to nearest integers, so the errors e₁, e₂ satisfy \|eᵢ\| ≤ n/2.  Then N(r)·n = N(r · … |  | Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern Number Theory", 2nd ed., Chapter 1, §4, Proposition 1.4.2 (ℤ[ω] is Euclidean). | 1 / `NumberTheory.EisensteinGCD`, `NumberTheory.EisensteinPrimes` |
| `NumberTheory.EisensteinGCD` (+ examples) | Greatest common divisors in the Eisenstein integers. The norm N(a + bω) = a² − ab + b² is nonnegative and vanishes only at 0, because 4N = (2a − b)² + 3b² (`four-norm`).  With the division of NumberTheory.EisensteinDivision (4N(r) ≤ 3N(b), so N(r) < N(b)), Algebra.EuclideanGCD gives extended gcds in ℤ[ω]. | `four-norm` | Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern Number Theory", 2nd ed., Chapter 1, §4 (ℤ[ω] is a principal ideal domain). | 1 / `NumberTheory.EisensteinPrimes` |
| `NumberTheory.GaussianDivision` (+ examples) | Division with small remainder in the Gaussian integers ℤ[i]. For a, b ∈ ℤ[i] with N(b) = n > 0 there are q, r with a = q b + r and 2 N(r) ≤ N(b).  In particular N(r) < N(b), so ℤ[i] is a Euclidean domain for the norm. Construction: write a · conj b = u + v i and round u/n and v/n to nearest integers q₁, q₂, so that \|u − q₁ n\| ≤ n/2 and \|v − q₂ n\| ≤ n/2. With q = q₁ + q₂ i and r = a − q b, N(r) · n = N(r · conj … |  | Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern Number Theory", 2nd ed., Chapter 1, §4, Proposition 1.4.1 (ℤ[i] is Euclidean).  Mathlib: `GaussianInt.instEuclideanDomain`, … | 1 / `NumberTheory.EisensteinDivision`, `NumberTheory.GaussianGCD`, `NumberTheory.TwoSquares` |
| `NumberTheory.GaussianGCD` (+ examples) | Greatest common divisors in the Gaussian integers. ℤ[i] with size N(x) = re² + im² is a Euclidean ring (NumberTheory.GaussianDivision), so Algebra.EuclideanGCD gives, for all a, b, a common divisor g = s a + t b that every common divisor divides. |  | Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern Number Theory", 2nd ed., Chapter 1, §4 (ℤ[i] is a principal ideal domain).  Mathlib: `GaussianInt.instEuclideanDomain`. | 1 / `NumberTheory.TwoSquares` |
| `Ring.QuadraticExtension` (+ examples) | The quadratic extension R[√d] of a commutative ring R. Elements are pairs a + b√d with a, b ∈ R, and √d·√d = d.  Conjugation sends a + b√d to a − b√d.  The norm is N(a + b√d) = a² − d·b², and the trace is Tr(a + b√d) = 2a.  This module proves: * conj-*      : conjugation is multiplicative; * conj-norm   : x · conj x = N x  (embedded as N x + 0√d); * norm-*      : N(xy) = N(x) N(y)  (Brahmagupta's identity); * … | `Zsqrtd.norm_mul` |  | 0 / `NumberTheory.GaussianDivision`, `NumberTheory.Pell` |
| `NumberTheory.CoprimeSquare` | Coprime factors of a square in ℤ. (1) `coprime-square`: if s·a + t·b = 1 and a·b = c·c, then a = d·d or a = −(d·d).  If moreover a ≥ 0, then a = d·d (`coprime-square-nonneg`). The sign cannot be dropped: a = b = −1, c = 1. This is `Algebra.CoprimePower.coprime-power` with exponent 2, whose unit η satisfies η = ±1 in ℤ.  Compare `Algebra.CoprimePowerInteger.integer-coprime-odd-power` (odd exponents). (2) … | `coprime-square`, `coprime-square-nonneg`, `Algebra.CoprimePower.coprime-power`, `square-divides`, `Int.sq_of_gcd_eq_one`, `not_fermat_42` |  | 0 / `NumberTheory.FermatFour`, `NumberTheory.PythagoreanTriple` |
| `NumberTheory.PythagoreanTriple` (+ examples) | Primitive Pythagorean triples over ℤ. `pythagorean-classification`: let a, b be coprime (s·a + t·b = 1), a = 2p + 1 odd and c = +C ≥ 0 with a² + b² = c².  Then there are M : ℕ and n : ℤ with s'·M + t'·n = 1 and a = M² − n²,    c = M² + n²,    b = ±2·M·n. Proof.  Not both a, b are odd (c² ≡ 2 mod 4), so b = 2w and c = 2q + 1. Put u = q + p + 1 = (c + a)/2 and v = q − p = (c − a)/2.  Then u·v = w², u + v = c, u − v = … | `pythagorean-classification`, `pythagorean-converse`, `Int.gcd x y = 1` |  | 1 / `NumberTheory.FermatFour` |
| `NumberTheory.PowerDivides` | hⁿ⁺¹ ∣ zⁿ⁺¹ implies h ∣ z in ℤ. `power-divides`: if zⁿ⁺¹ = hⁿ⁺¹·k then z = h·w. Write h = g·h₁, z = g·z₁ with a gcd certificate; cancelling gⁿ⁺¹ leaves z₁ⁿ⁺¹ = h₁·(h₁ⁿ·k), and h₁ is coprime to z₁ⁿ⁺¹, hence a unit. `pow-nz`: powers of nonzero integers are nonzero. `NumberTheory.CoprimeSquare.square-divides` is the case n = 1. | `power-divides`, `pow-nz`, `Algebra.CoprimePower.coprime-pow`, `square-divides`, `Int.pow_dvd_pow_iff` |  | 2 / `NumberTheory.CoprimeSquare`, `NumberTheory.FermatFour` |
