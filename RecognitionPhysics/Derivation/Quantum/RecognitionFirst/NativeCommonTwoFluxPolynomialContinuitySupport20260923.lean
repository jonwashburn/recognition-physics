import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonTwoFluxMatrixContinuitySupport20260923

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonTwoFluxPolynomialContinuitySupport20260923
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem continuous_quadratic_matrix {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℂ) :
    Continuous (fun c : ℝ => (c * c) • A + B) := by
  apply continuous_matrix
  intro i j
  simpa only [Matrix.add_apply, Matrix.smul_apply] using
    (((continuous_id.mul continuous_id).smul
      (continuous_const : Continuous (fun _ : ℝ => A i j))).add
      (continuous_const : Continuous (fun _ : ℝ => B i j)))

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonTwoFluxPolynomialContinuitySupport20260923
