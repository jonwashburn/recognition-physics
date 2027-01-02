import RecognitionPhysics.Derivation.Quantum.QubitCubic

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

theorem g_star : groundᴴ = ground := ground_density.1.isHermitian.eq
theorem e_star : excitedᴴ = excited := excited_density.1.isHermitian.eq
theorem ge : ground + excited = (1 : Q) := projections_add axis

theorem g_sq : ground * ground = ground :=
  positiveProjection_idempotent (show axis * axis = 1 by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [axis,Matrix.mul_apply,Fin.sum_univ_two])

theorem e_sq : excited * excited = excited := by
  rw [show excited = 1 - ground by rw [← ge,add_sub_cancel_left]]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,g_sq,sub_self,sub_zero]

theorem ge_zero : ground * excited = 0 := by
  rw [show excited = 1 - ground by rw [← ge,add_sub_cancel_left],
    Matrix.mul_sub,Matrix.mul_one,g_sq,sub_self]

theorem eg_zero : excited * ground = 0 := by
  rw [show excited = 1 - ground by rw [← ge,add_sub_cancel_left],
    Matrix.sub_mul,Matrix.one_mul,g_sq,sub_self]

theorem flip_eq : qubitZ * excited = ground * qubitZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [excited,ground,positiveProjection,negativeProjection,
      axis,qubitZ,Matrix.mul_apply,Fin.sum_univ_two]

theorem j_sq : jumpᴴ * jump = excited := by
  have h : qubitZᴴ = qubitZ := (qubitTests_hermitian false).eq
  have he : qubitZ * qubitZ = (1 : Q) := qubitTests_involution false
  rw [jump,conjTranspose_mul,h,e_star,Matrix.mul_assoc,← Matrix.mul_assoc qubitZ,
    he,Matrix.one_mul,e_sq]

theorem jj_star : jump * jumpᴴ = ground := by
  have h : qubitZᴴ = qubitZ := (qubitTests_hermitian false).eq
  have he : qubitZ * qubitZ = (1 : Q) := qubitTests_involution false
  rw [jump,conjTranspose_mul,h,e_star,← Matrix.mul_assoc,Matrix.mul_assoc qubitZ,
    e_sq,flip_eq,Matrix.mul_assoc,he,Matrix.mul_one]

def back (t : ℝ) := t • ground + excited

/-- Reverse the direction of the jump and choose a different amplitude. -/
def reverseK (t : ℝ) (b : Bool) : Q :=
  if b then Real.sqrt (weight t) • jumpᴴ else back t

theorem back_star : (back t)ᴴ = back t := by
  simp only [back,conjTranspose_add,conjTranspose_smul,star_trivial,g_star,e_star]

theorem reverse_tp (h : Cubic q t) : KrausTracePreserving (reverseK t) := by
  have hback : back t * back t = (t*t) • ground + excited := by
    simp only [back,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      g_sq,e_sq,eg_zero,ge_zero,smul_zero,zero_add,add_zero,smul_smul]
  simp only [KrausTracePreserving,Fintype.sum_bool,reverseK,Bool.false_eq_true,↓reduceIte,
    conjTranspose_smul,star_trivial,conjTranspose_conjTranspose,back_star,hback,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,jj_star,Real.mul_self_sqrt h.weight_nonneg]
  rw [← ge]
  unfold weight
  module

def turn (L X : Q) := L * X * Lᴴ

theorem expand (a b : ℝ) (X : Q) :
    turn (a • ground + b • excited) X =
      (a*a) • turn ground X + (b*b) • turn excited X +
        (a*b) • (ground*X*excited+excited*X*ground) := by
  simp only [turn,conjTranspose_add,conjTranspose_smul,star_trivial,g_star,e_star,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul]
  module

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
