import RecognitionPhysics.Derivation.Quantum.QubitDampingProbe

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

/-- The witness qubit and the test on it are independent of the decoder. -/
theorem floor {B : Type} [Fintype B] [DecidableEq B] (h : Cubic q t)
    {R : B → Q} {r : ℝ} (hr : Recovers (damp q) R r) : error t ≤ r := by
  have ht := marginal_density h
  obtain ⟨M,hm⟩ : ∃ M : Q, marginal t = Mᴴ * M :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr ht.1)
  have he : Mᴴ * (Mᴴ)ᴴ = marginal t := by rw [conjTranspose_conjTranspose,← hm]
  obtain ⟨hd,hf,hp⟩ := probe_pure Mᴴ (by rw [he,ht.2])
  have hh := hr.2 2 (probe Mᴴ) hd (probe Mᴴ) hf
  rw [hp,hd.2,Complex.one_re] at hh
  linarith only [(abs_le.mp hh).1,response_bound h hr.1 Mᴴ he]

/-- The least error for this damping family allows arbitrary finite Kraus decoders.
The upper bound works for every finite reference. The lower bound needs only a qubit. -/
theorem exact_error (h : Cubic q t) :
    IsLeast {r : ℝ | ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (R : B → Q), Recovers (damp q) R r} (error t) := by
  constructor
  · exact ⟨Bool,inferInstance,inferInstance,reverseK t,reverse_recovers h⟩
  · rintro _ ⟨B,fb,db,R,hr⟩
    exact floor h hr

theorem all_effects {D : ℝ} (h : Cubic (1-D) t) : error t ≤ fullOptimum D := by
  let q := 1-D
  have hp := h.lower
  have hq := h.upper
  have he : ScoreData (damp q) qubitTests (fun _ => Set.univ) (fun _ => 0)
      (fun _ => 1) (fun _ => (1+q)/2) := by
    intro j
    refine ⟨one_ne_zero,?_⟩
    simpa only [abs_one,one_mul] using
      (damp_scores hp hq j Set.univ (Set.mem_univ _) 0 1).isLUB
  have hne : curve D ∈ {r | FullBudget D r} := @budget_full _ _ (@pointwise_upper D)
  refine le_csInf (s := {r | FullBudget D r}) ⟨curve D,hne⟩ ?_
  intro r hr
  change FullBudget D r at hr
  obtain ⟨B,fb,db,R,_,hx⟩ := hr (damp q) (damp_tp hp hq)
  exact floor h (hx _ _ _ he ((deficit_eq q).trans (sub_sub_cancel _ _)))

theorem restricted {D : ℝ} (h : Cubic |1-D| t) : error t ≤ optimum D := by
  let q := |1-D|
  have hq := h.lower
  have hd := h.upper
  have hscore (j) : guessingSuccess (damp q) (readout j) (other j) (readout j) = (1+q)/2 := by
    have hr : readout j * qubitTests j = readout j := by
      unfold readout positiveProjection
      rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,tests_sharp.involution j,add_comm]
    rw [reading_formula _ (damp_tp hq hd),damp_tests hq hd,Matrix.mul_smul,hr,trace_smul,
      (readout_density j).2,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one]
  have hne : curve D ∈ {r | Budget D r} := @pointwise_upper D
  refine le_csInf (s := {r | Budget D r}) ⟨curve D,hne⟩ ?_
  intro r hr
  obtain ⟨B,fb,db,R,hR⟩ := budget_symmetric hr (damp_tp hq hd) readout_effect q hscore rfl
  exact floor h hR

/-- The previous damping obstruction was strict away from perfect transmission. -/
theorem sharper {D : ℝ} (h : Cubic |1-D| t) (hl : cosine < |1-D|) (hu : |1-D| < 1) :
    envelope D < error t ∧ error t ≤ optimum D := by
  refine ⟨?_,restricted h⟩
  dsimp only [envelope]
  rw [if_neg hl.not_ge]
  exact h.strict hu

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
