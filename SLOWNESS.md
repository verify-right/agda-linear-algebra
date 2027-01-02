
Checked alone with dependencies up to date, patched Agda 2.10.0 (281cb2a545), `-M8G`. Common cause: two syntactically different copies of one expensive term (a determinant, or `Sdiv`) at a concrete extension field. Agda unfolds both to compare them.

| Module (`LinearAlgebra.`) | Before | After | Change |
|---|---|---|---|
| `FiniteFieldQuadraticSumClosed` | not finished in 1600 s, 7 GB | 10.1 s, 1.9 GB | `FiniteFieldQuadraticSumRoots` states the norm identity with the resultant over F, `RK = embed (Res_F(π, f))` |
| `FiniteFieldQuadraticSumCountAt` | 4 min 24 s, 12.6 GB | 10.0 s, 1.8 GB | `Conj` is a product of named types instead of a record; `Sdiv` comes from `FiniteFieldQuadraticSumSeries`, which has no extension field |
| `FiniteFieldQuadraticSumCountAll` | heap exhausted at 8 GB | 9.4 s, 1.8 GB | the two changes above |

Lemmas over an extension field should be stated so that a determinant over that field does not occur in the type. If it must occur, prove the lemma for a variable field and instantiate it (`FiniteFieldNormResultantBase`).
