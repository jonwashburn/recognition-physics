import RecognitionPhysics.Derivation.Quantum.QubitDampingColumns

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {q t : ℝ}

def marginal (t : ℝ) := weight t • ground + t^2 • excited

theorem marginal_density (h : Cubic q t) : IsDensity (marginal t) := by
  refine ⟨(ground_density.1.smul h.weight_nonneg).add (excited_density.1.smul (sq_nonneg t)),?_⟩
  rw [marginal,trace_add,trace_smul,trace_smul,ground_density.2,excited_density.2,← add_smul]
  simp only [weight,sub_add_cancel,one_smul]

theorem sq_real (a : ℝ) (z : ℂ) : sq (a • z) = a*a*sq z := by
  simp only [sq,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem local_bound (h : Cubic q t) (D : Q) :
    ∑ b, sq (D * damp q b * marginal t).trace ≤
      firstMass q t * (D * ground * Dᴴ).trace.re +
      lastMass q t * (D * excited * Dᴴ).trace.re := by
  have hn : 0 ≤ 1-q*q := by nlinarith [h.lower,h.upper]
  have hv : 0 ≤ lastMass q t := by
    have hw := h.weight_nonneg
    have hq := h.lower
    have ht := h.pos
    unfold lastMass
    positivity
  have ha : sq (D*damp q true*marginal t).trace = firstMass q t * sq (D*jump).trace := by
    simp only [damp,↓reduceIte,marginal,Matrix.mul_assoc,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,j_g,j_e,Matrix.mul_zero,smul_zero,zero_add,trace_smul,sq_real,
      Real.mul_self_sqrt hn,firstMass]
    ring
  have hb : sq (D*damp q false*marginal t).trace =
      sq (weight t • (D*ground).trace + (q*t^2) • (D*excited).trace) := by
    simp only [damp,Bool.false_eq_true,↓reduceIte,stay,marginal,Matrix.mul_assoc,Matrix.mul_add,
      Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,g_sq,ge_zero,eg_zero,e_sq,Matrix.mul_zero,smul_zero,
      zero_add,add_zero,trace_add,trace_smul,smul_smul,mul_comm (t^2) q]
  rw [Fintype.sum_bool,ha,hb,col_g,col_e]
  linarith only [coherent h (D*ground).trace (D*excited).trace,
    mul_nonneg hv (sq_nn (D*jumpᴴ).trace)]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
