
## LinearAlgebra.FiniteFieldQuadraticSumClosed (2027-01-02)
`QS.Conjugates R.RK {!!} R.res-embed` checks in ~10 s. Supplying `R.norm-res-root` (inferred type, coefficients `V.coeffπ`, norm over `p₀`/`KR.isCommutativeRing`) did not finish in 1600 s, ~7 GB (MEM=16G). Not tuned further. Suspect: the conversion of the inferred `norm-res-map` type against `norm q₀ … ≡ RK e i I ^K t`.

## LinearAlgebra.FiniteFieldQuadraticSumCountAt / CountAll (2027-01-02)
CountAt (f₀ abstract with f₀ ≡ Resultant.monic, hypotheses as record `Conj`): 4m24, ~12.6 GB RSS (-M12G). With f₀ := Resultant.monic inlined: heap exhausted at 16 GB (restating norm-res-root over a computed f). CountAll (instantiates CountAt per r via monic-irreducible-exists): heap exhausted at 8 GB in 2m15 (possibly rechecking CountAt); not verified.
