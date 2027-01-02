import RecognitionPhysics.Derivation.Quantum.QubitReverse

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

theorem g_j : ground * jump = jump := by
  rw [jump,flip_eq,← Matrix.mul_assoc,g_sq]

theorem e_j : excited * jump = 0 := by
  rw [jump,flip_eq,← Matrix.mul_assoc,eg_zero,Matrix.zero_mul]

theorem j_g : jump * ground = 0 := by
  rw [jump,Matrix.mul_assoc,eg_zero,Matrix.mul_zero]

theorem j_e : jump * excited = jump := by
  rw [jump,Matrix.mul_assoc,e_sq]

theorem diagonal (h : Cubic q t) (X : Q) :
    turn (t • ground + q • excited) X + ((1-q*q)*weight t) • turn excited X =
      (1-error t) • X + turn (weight t • ground + (q*t-t^2) • excited) X := by
  have hX : X = turn ground X + turn excited X + (ground*X*excited+excited*X*ground) := by
    have he := expand 1 1 X
    simp only [one_smul,mul_one,ge] at he
    exact (show X = turn 1 X by simp [turn]).trans he
  have hh : t*q = 1-error t + weight t*(q*t-t^2) := by
    unfold error weight
    linear_combination h.cube
  have hb : q*q = 1-error t + (q*t-t^2)*(q*t-t^2) - (1-q*q)*weight t := by
    unfold error weight
    linear_combination 2*h.cube
  have ha : t*t = 1-error t + weight t*weight t := by unfold error weight; ring
  conv_rhs => lhs; rhs; rw [hX]
  rw [expand,expand,ha,hh]
  conv_lhs => lhs; lhs; rhs; lhs; rw [hb]
  module

def residue (q t : ℝ) : Fin 3 → Q :=
  ![weight t • ground + (q*t-t^2) • excited,
    (Real.sqrt (1-q*q)*t) • jump,Real.sqrt (weight t) • jumpᴴ]

theorem turn_scale (a : ℝ) (J X : Q) : turn (a • J) X = (a*a) • turn J X := by
  simp only [turn,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem split (J K L X : Q) (a : ℝ) :
    turn J (a • turn K X + turn L X) = a • turn (J*K) X + turn (J*L) X := by
  simp only [turn,conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem decomposition (h : Cubic q t) (X : Q) :
    krausReport (reverseK t) (krausReport (damp q) X) =
      (1-error t) • X + krausReport (residue q t) X := by
  have hn : 0 ≤ 1-q*q := by nlinarith [h.lower,h.upper]
  have ha : back t * jump = t • jump := by
    rw [back,Matrix.add_mul,Matrix.smul_mul,g_j,e_j,add_zero]
  have hb : jumpᴴ * stay q = jumpᴴ := by
    apply_fun Matrix.conjTranspose using Matrix.conjTranspose_injective
    simp only [stay,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_add,
      conjTranspose_smul,star_trivial,g_star,e_star,Matrix.add_mul,Matrix.smul_mul,
      g_j,e_j,smul_zero,add_zero]
  have hc : back t * stay q = t • ground + q • excited := by
    simp only [back,stay,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      g_sq,e_sq,eg_zero,ge_zero,smul_zero,zero_add,add_zero]
  have hs : (Real.sqrt (1-q*q)*t)*(Real.sqrt (1-q*q)*t) = (1-q*q)*(t*t) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hn]
  have hd := diagonal h X
  simp only [krausReport,Fintype.sum_bool,reverseK,damp,Bool.false_eq_true,
    ↓reduceIte,Fin.sum_univ_succ,residue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,← show ∀ A B : Q, turn A B = A * B * Aᴴ from fun _ _ => rfl,turn_scale,hs,
    Real.mul_self_sqrt hn,Real.mul_self_sqrt h.weight_nonneg]
  simp only [split,ha,hb,hc,j_sq,turn_scale]
  rw [show turn (t • ground + q • excited) X =
     (1-error t) • X + turn (weight t • ground + (q*t-t^2) • excited) X -
      ((1-q*q)*weight t) • turn excited X by exact eq_sub_of_add_eq hd]
  module

/-- This decoder attains the bound simultaneously for every finite reference. -/
theorem reverse_recovers (h : Cubic q t) : Recovers (damp q) (reverseK t) (error t) := by
  have hR := identity_recovery (damp_tp h.lower h.upper) (reverse_tp h)
    (residue q t) (1-error t) (decomposition h)
  rwa [sub_sub_cancel] at hR

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
