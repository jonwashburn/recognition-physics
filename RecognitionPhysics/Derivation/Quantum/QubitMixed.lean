import RecognitionPhysics.Derivation.Quantum.QubitSpectrum

/-!
# A determinant inequality for two positive slack matrices

The two traces below can have opposite signs. The determinant of
their joint slack controls the magnitude of the negative product.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]


theorem trace_real {L X : Q} (hl : L.IsHermitian) (hx : X.IsHermitian) :
    (L * X).trace.im = 0 := by
  have h := trace_conjTranspose (L*X)
  rw [conjTranspose_mul,hl.eq,hx.eq,trace_mul_comm] at h
  have hi := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at hi
  linarith

theorem mixed_trace {L : Q} (hz : L.trace = 0) (X Y : Q) :
    (L*X*L*Y).trace = (L*X).trace*(L*Y).trace - L.det*((X+Y).det-X.det-Y.det) := by
  have he : L 1 1 = -L 0 0 := by
    rw [trace_fin_two] at hz
    exact eq_neg_of_add_eq_zero_right hz
  simp only [trace_fin_two,det_fin_two,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,he]
  ring

theorem negative_product {L X Y : Q} {b t : ℝ} (hl : L.IsHermitian)
    (hz : L.trace = 0) (hd : L.det = -(b:ℂ)) (hb : 0 ≤ b) (hu : b ≤ t^2)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    -(L*X).trace.re * (L*Y).trace.re ≤ t^2 * (X+Y).det.re := by
  have hc := hx.mul_mul_conjTranspose_same L
  rw [hl.eq] at hc
  have h := trace_pos hc hy
  rw [mixed_trace hz,hd,Complex.sub_re,Complex.mul_re,Complex.mul_re,
    trace_real hl hx.isHermitian,zero_mul,sub_zero,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.sub_re,
    Complex.sub_re] at h
  linarith only [h,mul_nonneg hb (Complex.nonneg_iff.mp hx.det_nonneg).1,
    mul_nonneg hb (Complex.nonneg_iff.mp hy.det_nonneg).1,
    mul_le_mul_of_nonneg_right hu (Complex.nonneg_iff.mp (hx.add hy).det_nonneg).1]

theorem compress (T L : Q) :
    T * L * T = (L*T).trace • T + T.det • L - (L.trace * T.det) • (1:Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem combination (T P : Q) (a b c : ℂ) :
    (a • P - b • T + c • (1:Q)).det =
      a^2*P.det + b^2*T.det + c^2 + a*b*((P*T).trace-P.trace*T.trace) +
        a*c*P.trace - b*c*T.trace := by
  simp [det_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
