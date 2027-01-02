import RecognitionPhysics.Derivation.Quantum.QubitSignal

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection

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

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq O]
  {K : A → Matrix O (Fin 2) ℂ} {F : Bool → Matrix O O ℂ} {p : ℝ}

/-- On a trace-one input, the erasure contribution is independent of the input. -/
theorem flag_probability (hk : KrausTracePreserving K) (hp : 0 ≤ p) (hu : p ≤ 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hx : X.trace = 1) (G : Matrix (Option O) (Option O) ℂ) :
    effectProbability (compose (erase O p) K) X G =
      p * effectProbability K X ((keep O)ᴴ * G * keep O) +
      (1-p) * (G * Matrix.single none none 1).trace.re := by
  classical
  have eq (Y : Matrix O O ℂ) :
      (G * (keep O * Y * (keep O)ᴴ)).trace = ((keep O)ᴴ * G * keep O * Y).trace := by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc G, trace_mul_cycle, ← Matrix.mul_assoc]
  rw [effectProbability, report_compose, erase_report hp hu, krausReport_trace _ hk, hx,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul, eq,
    Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  rfl

theorem flag_score (hk : KrausTracePreserving K) (hp : 0 ≤ p) (hu : p ≤ 1)
    (j : Bool) (G : Matrix (Option O) (Option O) ℂ) :
    guessingSuccess (compose (erase O p) K) (readout j) (other j) G =
      p * guessingSuccess K (readout j) (other j) ((keep O)ᴴ * G * keep O) + (1-p)/2 := by
  have ht := trace_preserving_compose (erase_tp O hp hu) hk
  rw [guessingSuccess, guessingSuccess, effectProbability_complement _ ht (other_density j).2,
    effectProbability_complement _ hk (other_density j).2,
    flag_probability hk hp hu (readout_density j).2,
    flag_probability hk hp hu (other_density j).2]
  ring

theorem flag_maxima (hk : KrausTracePreserving K) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hF : Maxima K F) :
    Maxima (compose (erase O p) K) (fun j => keep O * F j * (keep O)ᴴ) := by
  intro j
  refine ⟨extend (hF j).1, ?_⟩
  intro G hg
  rw [flag_score hk hp hu, flag_score hk hp hu, compress_extend]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((hF j).2 _ (compress hg)) hp) _

/-- Flagging a fraction 1-p of the outputs multiplies the total full-access
signal by exactly p. The two tests may have different optimal scores. -/
theorem flag_signal (hk : KrausTracePreserving K) (hp : 0 ≤ p) (hu : p ≤ 1)
    (F : Bool → Matrix O O ℂ) :
    signal (compose (erase O p) K) (fun j => keep O * F j * (keep O)ᴴ) = p * signal K F := by
  rw [signal, signal, flag_score hk hp hu, flag_score hk hp hu, compress_extend, compress_extend]
  ring

theorem fraction {q r : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ p*r = q := by
  rcases hr.eq_or_lt with he | hl
  · exact ⟨1, zero_le_one, le_rfl, by rw [one_mul, he]⟩
  · have hpos := hq.trans_lt hl
    exact ⟨q/r, div_nonneg hq hpos.le, (div_le_one hpos).mpr hr,
      div_mul_cancel₀ _ hpos.ne'⟩

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection
