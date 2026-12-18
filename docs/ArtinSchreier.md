# Artin–Schreier exactness for finite fields

Let F ⊂ K be finite fields with |F| = q and [K : F] = d, and let Φ(x) = x^q. The sequence

    0 → F → K --(Φ − id)--> K --Tr--> F → 0,     Tr(x) = x + x^q + … + x^(q^(d−1)),

is exact. Equivalently, y ∈ K has the form x^q − x exactly when Tr(y) = 0, and the solutions x form a coset of F. Over 𝔽₂ this decides when x² + x = y is solvable, the step used to solve quadratic equations in characteristic two.

References: S. Lang, *Algebra*, rev. 3rd ed., GTM 211, Springer, 2002, Ch. VI, §6, Theorems 6.3 (additive Hilbert 90) and 6.4 (Artin–Schreier); R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge, 1997, Theorems 2.14, 2.23 and 2.25. The modules below are independent constructive proofs, not ports.

## Interface and assumptions

[EffectiveFiniteExtension](../src/LinearAlgebra/EffectiveFiniteExtension.agda) supplies fields on `Fin q` and `Fin Q`, an injective homomorphism `embed`, a basis with inverse coordinate maps, `Q ≡ q ^ d`, and injectivity of coordinates. The last field is needed because without function extensionality two coordinate functions that agree pointwise need not give equal elements under `expand`.

[PrimeCharacteristic](../src/LinearAlgebra/PrimeCharacteristic.agda) adds q = p^k with p prime and p·1 = 0 in K. Every finite field has this form, but the library does not yet derive it, so it is a hypothesis. It is used only to show that Φ is additive.

## The proof

**Fixed points** ([FrobeniusFixedField](../src/LinearAlgebra/FrobeniusFixedField.agda)). Every element of F satisfies a^q = a (`FiniteFieldFrobenius.frobenius`), and so does its image in K. The polynomial X^q − X has degree q, so it has at most q roots (`roots-bound`). If x^q = x for some x outside the image of F, the q elements of F together with x would be q + 1 roots. Finite search therefore finds a preimage of every fixed point (`fixed-preimage`).

**Φ is a ring map with Φ^d = id** ([FrobeniusAdditive](../src/LinearAlgebra/FrobeniusAdditive.agda)). In characteristic p, (x + y)^p = x^p + y^p; iterating k times gives additivity of x ↦ x^(p^k). Also Φ^d(x) = x^(q^d) = x^|K| = x.

**The trace lands in F** ([FrobeniusTrace](../src/LinearAlgebra/FrobeniusTrace.agda)). With Trₙ(x) = Σ_{i<n} Φⁱ(x), induction on n gives

    Φ(Trₙ x) + x = Trₙ x + Φⁿ(x).

At n = d the last term is x, so Φ(Tr x) = Tr x. Tr is additive and commutes with multiplication by fixed elements.

**The trace is onto** ([TraceSurjective](../src/LinearAlgebra/TraceSurjective.agda)). Tr is evaluation of the polynomial Σ_{i<d} X^(q^i), of degree q^(d−1) < q^d = |K|, so it does not vanish everywhere. If t = Tr(x₀) ≠ 0 then Tr(b t⁻¹ x₀) = b for every b ∈ F. The usual shortcut Tr(1) = d fails when p divides d; for 𝔽₂ ⊂ 𝔽₄, Tr(1) = 1 + 1 = 0.

**Exactness** ([ArtinSchreier](../src/LinearAlgebra/ArtinSchreier.agda)). Tr(Φx − x) = Tr x − Tr x = 0. Conversely, suppose Tr y = 0. Choose θ with Tr θ = 1, let sᵢ = Trᵢ(y), and put

    S = Σ_{i<d} sᵢ Φⁱ(θ).

Since Φ(sᵢ) + y = sᵢ₊₁, s₀ = 0 and s_d = Tr y = 0, induction gives Φ(S) + y·Tr(Φθ) = S. Here Tr(Φθ) = Φ(Tr θ) = 1, so x = −S satisfies Φx − x = y (`solve`). Two solutions differ by a fixed point, which is an element of F; `Fibre` gives the bijection a ↦ x₀ + a between F and the solutions.

This explicit formula replaces a rank–nullity argument: it produces the preimage directly and needs no Gaussian elimination.

**Coordinates** ([ArtinSchreierMatrix](../src/LinearAlgebra/ArtinSchreierMatrix.agda)). In the basis of K over F, Φ − id is the d × d matrix D with columns the coordinates of Φ(bⱼ) − bⱼ, and Tr is the row T with entries Tr(bⱼ). The library proves T·D = 0, that every v with Tv = 0 equals Du for an explicit u, and that Du = 0 forces u to be a multiple of the coordinates of 1.

## Example: 𝔽₂ ⊂ 𝔽₄

[ArtinSchreierF4](../src/LinearAlgebra/ArtinSchreierF4.agda) represents 𝔽₄ = 𝔽₂(ω), ω² = ω + 1, as `Fin 4`. Its field laws are checked by exhaustive evaluation. Here Tr(x) = x + x² and Φ(x) − x = x² + x. Every equation below is checked by `refl`:

| x | 0 | 1 | ω | ω + 1 |
|---|---|---|---|---|
| Tr x | 0 | 0 | 1 | 1 |
| x² + x | 0 | 0 | 1 | 1 |

In the basis (1, ω), D = [[0, 1], [0, 0]] and T = [0, 1]. The search returns θ = ω. For y = 1, `solve` returns x = ω + 1, and the fibre over 1 is {ω, ω + 1}.
