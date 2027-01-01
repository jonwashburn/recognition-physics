import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeUnitaryLog
open Matrix Complex NormedSpace selfAdjoint Unitary
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : CStarAlgebra (Matrix ι ι ℂ) where

theorem expUnitary_arg_matrix (u : unitary (Matrix ι ι ℂ)) :
    expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext
  have hcont : ContinuousOn Complex.arg (spectrum ℂ (u : Matrix ι ι ℂ)) :=
    (u : Matrix ι ι ℂ).finite_spectrum.continuousOn _
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp,
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : Matrix ι ι ℂ)]
  refine cfc_congr fun y hy => ?_
  have hy1 : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have hlog : Complex.I * y.arg = Complex.log y :=
    Complex.ext (by simp [Complex.log_re, hy1]) (by simp [Complex.log_im])
  simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log (by aesop)

def argumentMatrix (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : Matrix ι ι ℂ :=
  (argSelfAdjoint (⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩ :
    unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ)

theorem argumentMatrix_hermitian (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    (argumentMatrix U hU).IsHermitian :=
  (argSelfAdjoint (⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩ :
    unitary (Matrix ι ι ℂ))).2

theorem exp_argumentMatrix (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    NormedSpace.exp ℝ (Complex.I • argumentMatrix U hU) = U := by
  have h := congrArg (fun u : unitary (Matrix ι ι ℂ) => (u : Matrix ι ι ℂ))
    (expUnitary_arg_matrix (⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩))
  simpa only [expUnitary_coe, argumentMatrix,
    NormedSpace.exp_eq_exp ℂ ℝ] using h

theorem exists_hermitian_log (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    ∃ H : Matrix ι ι ℂ, H.IsHermitian ∧ NormedSpace.exp ℝ (Complex.I • H) = U :=
  ⟨argumentMatrix U hU, argumentMatrix_hermitian U hU, exp_argumentMatrix U hU⟩

def SpecialUnitaryLogarithms (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ U : Matrix ι ι ℂ, Uᴴ * U = 1 → Matrix.det U = 1 →
    ∃ X : Matrix ι ι ℂ, Xᴴ = -X ∧ Matrix.trace X = 0 ∧ NormedSpace.exp ℝ X = U

end RecognitionPhysics.Derivation.Quantum.CubeUnitaryLog
