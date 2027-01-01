import RecognitionPhysics.Consciousness.ConsequentialDecisionRecovery
import RecognitionPhysics.Consciousness.SupremumDecisionRecovery
import RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples

namespace RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery

open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.PerfectEffectRecovery
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionFamily
open RecognitionPhysics.Consciousness.ConsequentialDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples

noncomputable section

variable {I O A J : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O] [DecidableEq A]

theorem supremum_unordered_decision_recovery [LinearOrder I]
    (K : A → Matrix O I ℂ) (base : I) (htp : KrausTracePreserving K)
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (hdec : ∀ j k, j < k →
      OrientedCalibratedSupremum available a c K (basisState j) (basisState k) ∧
      OrientedCalibratedSupremum available a c K (plusState j k) (minusState j k)) :
    FullRecoveryTarget K ∧ ReversibleFormTarget K := by
  have hpair : UnorderedBinaryGuesses K := by
    intro j k hjk
    have hd := hdec j k hjk
    exact ⟨oriented_calibrated_supremum_perfectlyDistinguished available a c K htp
        ⟨basisState_posSemidef j, basisState_trace j⟩
        ⟨basisState_posSemidef k, basisState_trace k⟩ hd.1,
      oriented_calibrated_supremum_perfectlyDistinguished available a c K htp
        ⟨plusState_posSemidef j k, plusState_trace j k (ne_of_lt hjk)⟩
        ⟨minusState_posSemidef j k, minusState_trace j k (ne_of_lt hjk)⟩ hd.2⟩
  have hall := unordered_binary_guesses_suffice K htp hpair
  exact ⟨finite_binary_decision_recovery K base htp hall,
    finite_binary_decision_reversibleForm K base htp hall⟩

theorem supremum_sharp_decision_recovery
    (K : A → Matrix O I ℂ) (base : I) (htp : KrausTracePreserving K)
    (S : J → Matrix I I ℂ) (hS : ∀ j, (S j).IsHermitian)
    (hSS : ∀ j, S j * S j = 1)
    (hplus : ∀ j, positiveProjection (S j) ≠ 0)
    (hminus : ∀ j, negativeProjection (S j) ≠ 0)
    (hcomm : ScalarJointCommutant S)
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (hdec : ∀ j, OrientedCalibratedSupremum available a c K
      (projectorState (positiveProjection (S j)))
      (projectorState (negativeProjection (S j)))) :
    FullRecoveryTarget K ∧ ReversibleFormTarget K := by
  have hperfect : PerfectSharpDecisions K S := by
    intro j
    exact oriented_calibrated_supremum_perfectlyDistinguished available a c K htp
      ⟨projectorState_posSemidef (positiveProjection_hermitian (hS j))
          (positiveProjection_idempotent (hSS j)),
        projectorState_trace (positiveProjection_hermitian (hS j))
          (positiveProjection_idempotent (hSS j)) (hplus j)⟩
      ⟨projectorState_posSemidef (negativeProjection_hermitian (hS j))
          (negativeProjection_idempotent (hSS j)),
        projectorState_trace (negativeProjection_hermitian (hS j))
          (negativeProjection_idempotent (hSS j)) (hminus j)⟩ (hdec j)
  exact ⟨sharp_decision_recovery K base htp S hS hSS hplus hminus hcomm hperfect,
    sharp_decision_reversibleForm K base htp S hS hSS hplus hminus hcomm hperfect⟩

theorem two_qubit_consequence_suprema_fullRecovery
    (K : A → Matrix O (Fin 2) ℂ) (htp : KrausTracePreserving K)
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (hdec : ∀ j, OrientedCalibratedSupremum available a c K
      (projectorState (positiveProjection (qubitTests j)))
      (projectorState (negativeProjection (qubitTests j)))) :
    FullRecoveryTarget K ∧ ReversibleFormTarget K :=
  supremum_sharp_decision_recovery K 0 htp qubitTests
    qubitTests_hermitian qubitTests_involution
    qubitTests_positive_nonzero qubitTests_negative_nonzero
    qubitTests_scalar_joint_commutant available a c hdec

end
end RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery
