{-# OPTIONS --safe --without-K #-}
-- Entry point: imports every module of the library.
module Everything where

import Algebra.Alternating
import Counting.Finite
import Counting.FiniteBridge
import Counting.FunctionCount
import Counting.Parametrized
import Counting.WeightedFinite
import LinearAlgebra.AffineSolve
import LinearAlgebra.AffineView
import LinearAlgebra.ConditionalAffine
import LinearAlgebra.ConditionalFibre
import LinearAlgebra.Elimination
import LinearAlgebra.EncodeLinear
import LinearAlgebra.Factorization
import LinearAlgebra.HypergraphDimension
import LinearAlgebra.ImageCount
import LinearAlgebra.KernelBasis
import LinearAlgebra.KernelCount
import LinearAlgebra.KernelDimension
import LinearAlgebra.RankCertificate
import LinearAlgebra.RankMinors
import LinearAlgebra.RankMono
import LinearAlgebra.RankTranspose
import LinearAlgebra.ReducedEchelon
import LinearAlgebra.ReducedEchelon.Existence
import LinearAlgebra.ReducedEchelon.Shape
import LinearAlgebra.SolutionCount
import LinearAlgebra.TensorKernel
import LinearAlgebra.TensorKernelNullity
import Matrix.Adjugate
import Matrix.CauchyBinet
import Matrix.Determinant
import Matrix.Determinant.Sign
import Matrix.Determinant.Transpose
import Matrix.Kronecker
import Matrix.KroneckerVec
import Ring.FiniteTable
import Ring.IntegerSolver
import Tensor.Index
import Tensor.Finite
import Tensor.FiniteExample
import Tensor.Naturality
import Tensor.Restriction
import Tensor.Product
import Tensor.CutRank
