import RecognitionPhysics.Derivation.Quantum.CubeExactExponentialReachability
import RecognitionPhysics.Derivation.Quantum.CubeUnitaryLog

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeExactMatrixReachability
open Matrix NormedSpace CubeExactTangentLie CubeExactExponentialReachability CubeUnitaryLog
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local instance : CStarAlgebra (Matrix ι ι ℂ) where

theorem unitary_mem_of_full_tangent (G : Submonoid (Matrix ι ι ℂ))
    (hunit : ∀ U ∈ G, U ∈ unitary (Matrix ι ι ℂ))
    (hfull : ∀ X ∈ skewAdjoint (Matrix ι ι ℂ), X ∈ tangent G)
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : U ∈ G := by
  obtain ⟨H, hH, he⟩ := exists_hermitian_log U hU
  have hX : Complex.I • H ∈ skewAdjoint (Matrix ι ι ℂ) := by
    apply skewAdjoint.mem_iff.mpr
    change (Complex.I • H)ᴴ = -(Complex.I • H)
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hm := exp_mem_of_full_tangent G hunit hfull hX 1
  simpa only [one_smul, he] using hm

end RecognitionPhysics.Derivation.Quantum.CubeExactMatrixReachability
