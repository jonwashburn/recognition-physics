import RecognitionPhysics.Derivation.Quantum.QubitKrausRank

/-!
# Attainment for one conditional qubit decoder
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax Curvature
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

theorem tp_compact (J : Type) [Fintype J] :
    IsCompact {L : J → Q | KrausTracePreserving L} := by
  have hs : IsClosed {L : J → Q | KrausTracePreserving L} :=
    isClosed_eq (f := fun L : J → Q => budget L) (by unfold budget;fun_prop) continuous_const
  have hb : IsCompact {L : J → Q | ∀ a i j, L a i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine hb.of_isClosed_subset hs ?_
  intro L hL a i j
  have he : ((∑ b, (L b)ᴴ * L b) j j).re = 1 := by
    rw [show (∑ b, (L b)ᴴ * L b) = 1 from hL,Matrix.one_apply_eq,Complex.one_re]
  have hp (w : ℂ) : (star w * w).re = ‖w‖^2 := by
    rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq w),
      Complex.normSq_eq_conj_mul_self,Complex.star_def]
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,hp] at he
  have hm : ‖L a i j‖^2 ≤ 1 := by
    rw [← he]
    exact (Finset.single_le_sum (f := fun k => ‖L a k j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun b => ∑ k, ‖L b k j‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith only [hm]

theorem best_block (L : A → Q) (T : Q) :
    ∃ R : Four → Q, KrausTracePreserving R ∧
      ∀ (J : Type) (_ : Fintype J) (S : J → Q), KrausTracePreserving S →
        fidelity L S T ≤ fidelity L R T := by
  have hn : {R : Four → Q | KrausTracePreserving R}.Nonempty := by
    refine ⟨fun p => if p=(0,0) then 1 else 0,?_⟩
    change (∑ p : Four, (if p=(0,0) then (1:Q) else 0)ᴴ * (if p=(0,0) then (1:Q) else 0)) = 1
    rw [Finset.sum_eq_single (0,0)]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  have hc : Continuous (fun R : Four → Q => fidelity L R T) := by
    unfold fidelity size compose
    fun_prop
  obtain ⟨R,hR,hm⟩ := (tp_compact Four).exists_isMaxOn hn hc.continuousOn
  refine ⟨R,hR,?_⟩
  intro J f S hS
  obtain ⟨N,h⟩ := compress S
  rw [h.decoder]
  exact hm (show budget N = 1 from h.budget_eq.symm.trans hS)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
