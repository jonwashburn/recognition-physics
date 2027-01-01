import RecognitionPhysics.Consciousness.ConsequentialDecisionRecovery

namespace RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples

open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open scoped BigOperators Matrix

noncomputable section

def qubitZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def qubitX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def qubitTests (j : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if j then qubitX else qubitZ

theorem qubitTests_hermitian (j : Bool) : (qubitTests j).IsHermitian := by
  cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [qubitTests, qubitX, qubitZ, Matrix.conjTranspose_apply]

theorem qubitTests_involution (j : Bool) : qubitTests j * qubitTests j = 1 := by
  cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [qubitTests, qubitX, qubitZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem qubitTests_positive_nonzero (j : Bool) : positiveProjection (qubitTests j) ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  cases j <;> norm_num [positiveProjection, qubitTests, qubitX, qubitZ] at h00

theorem qubitTests_negative_nonzero (j : Bool) : negativeProjection (qubitTests j) ≠ 0 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  cases j <;> norm_num [negativeProjection, qubitTests, qubitX, qubitZ] at h11

theorem qubitTests_scalar_joint_commutant : ScalarJointCommutant qubitTests := by
  intro G hG
  have hz01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (hG false)
  have hz10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) (hG false)
  have hx01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (hG true)
  simp [qubitTests, qubitZ, Matrix.mul_apply, Fin.sum_univ_two] at hz01 hz10
  simp [qubitTests, qubitX, Matrix.mul_apply, Fin.sum_univ_two] at hx01
  have h01 : G 0 1 = 0 := by
    have h2 : (2 : ℂ) * G 0 1 = 0 := by linear_combination -hz01
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h10 : G 1 0 = 0 := by
    have h2 : (2 : ℂ) * G 1 0 = 0 := by linear_combination hz10
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  refine ⟨G 0 0, ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> simp [h01, h10, hx01]

theorem two_qubit_decisions_fullRecovery
    {O A : Type*} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (K : A → Matrix O (Fin 2) ℂ) (htp : KrausTracePreserving K)
    (hdec : PerfectSharpDecisions K qubitTests) : FullRecoveryTarget K :=
  ConsequentialDecisionRecovery.sharp_decision_recovery K 0 htp qubitTests
    qubitTests_hermitian qubitTests_involution
    qubitTests_positive_nonzero qubitTests_negative_nonzero
    qubitTests_scalar_joint_commutant hdec

theorem two_calibrated_qubit_decisions_fullRecovery
    {O A : Type*} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (K : A → Matrix O (Fin 2) ℂ) (htp : KrausTracePreserving K)
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (hdec : ∀ j, CalibratedDecisionRecovery.PreservesCalibratedOptimum available a c K
      (projectorState (positiveProjection (qubitTests j)))
      (projectorState (negativeProjection (qubitTests j)))) :
    FullRecoveryTarget K ∧ FiniteRecoveryChannel.ReversibleFormTarget K :=
  ConsequentialDecisionRecovery.calibrated_sharp_decision_recovery K 0 htp qubitTests
    qubitTests_hermitian qubitTests_involution
    qubitTests_positive_nonzero qubitTests_negative_nonzero
    qubitTests_scalar_joint_commutant available a c hdec

end
end RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
