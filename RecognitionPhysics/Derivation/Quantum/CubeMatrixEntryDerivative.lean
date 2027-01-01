import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Matrix.Basis

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeMatrixEntryDerivative
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : CStarAlgebra (Matrix ι ι ℂ) where

theorem hasDerivAt_of_entries {γ : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}
    (h : ∀ a b, HasDerivAt (fun t => γ t a b) (X a b) 0) :
    HasDerivAt γ X 0 := by
  have hs (M : Matrix ι ι ℂ) :
      (∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ)) = M := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
      (Matrix.matrix_eq_sum_single M).symm
  have hd : HasDerivAt
      (fun t : ℝ => ∑ a, ∑ b, γ t a b • Matrix.single a b (1 : ℂ))
      (∑ a, ∑ b, X a b • Matrix.single a b (1 : ℂ)) 0 := by
    apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.fun_sum
    intro b _
    exact (h a b).smul_const (Matrix.single a b (1 : ℂ))
  simpa only [hs] using hd

end RecognitionPhysics.Derivation.Quantum.CubeMatrixEntryDerivative
