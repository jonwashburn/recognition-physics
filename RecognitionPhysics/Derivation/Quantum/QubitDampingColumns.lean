import RecognitionPhysics.Derivation.Quantum.QubitReverseExact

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

def sq (z : ℂ) := (z * star z).re

theorem sq_nn (z : ℂ) : 0 ≤ sq z := by
  simp only [sq,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg z.re,sq_nonneg z.im]

theorem column (D J P S : Q) (hj : J * Jᴴ = P) (he : J * S = J)
    (hst : Sᴴ = S) (hs : S*S = S) (ht : S.trace = 1) :
    (S * (D * P * Dᴴ)).trace.re = sq (D*J).trace := by
  have ha : S * (D*J) = (D*J).trace • S := by
    have hh := rank_one hs ht (D*J)
    rw [Matrix.mul_assoc S,Matrix.mul_assoc D,he,trace_mul_comm S,
      Matrix.mul_assoc D,he] at hh
    exact hh
  have hd : S * (D*J)ᴴ = (D*J)ᴴ := by
    have hh := congrArg Matrix.conjTranspose (show (D*J) * S = D*J by
      rw [Matrix.mul_assoc,he])
    rwa [conjTranspose_mul,hst] at hh
  rw [← hj,← Matrix.mul_assoc D,Matrix.mul_assoc (D*J),
    ← conjTranspose_mul,← Matrix.mul_assoc S,ha,Matrix.smul_mul,trace_smul,
    hd,trace_conjTranspose]
  rfl

theorem col_g (D : Q) :
    (D * ground * Dᴴ).trace.re = sq (D*ground).trace + sq (D*jump).trace := by
  rw [← column D ground ground ground (by rw [g_star,g_sq]) g_sq g_star g_sq ground_density.2,
    ← column D jump ground excited jj_star j_e e_star e_sq excited_density.2,
    ← Complex.add_re,← trace_add,← Matrix.add_mul,ge,Matrix.one_mul]

theorem col_e (D : Q) :
    (D * excited * Dᴴ).trace.re = sq (D*excited).trace + sq (D*jumpᴴ).trace := by
  have hj : jumpᴴ * ground = jumpᴴ := by
    simpa only [conjTranspose_mul,g_star] using congrArg Matrix.conjTranspose g_j
  rw [← column D excited excited excited (by rw [e_star,e_sq]) e_sq e_star e_sq excited_density.2,
    ← column D jumpᴴ excited ground (by rw [conjTranspose_conjTranspose,j_sq]) hj g_star g_sq
      ground_density.2,
    ← Complex.add_re,← trace_add,← Matrix.add_mul,add_comm excited ground,ge,Matrix.one_mul]

def firstMass (q t : ℝ) := (1-q*q)*(t^2)^2

def lastMass (q t : ℝ) := (q*t^2)^2 + weight t*q*t*t^2

theorem coherent (h : Cubic q t) (a b : ℂ) :
    sq (weight t • a + (q*t^2) • b) ≤ firstMass q t * sq a + lastMass q t * sq b := by
  have he : firstMass q t * sq a + lastMass q t * sq b -
      sq (weight t • a + (q*t^2) • b) = weight t*q*t*sq (a - t • b) := by
    rw [firstMass,h.first,lastMass]
    simp only [sq,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul]
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (mul_nonneg h.weight_nonneg h.lower) h.pos.le) (sq_nn _)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
