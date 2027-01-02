import RecognitionPhysics.Derivation.Quantum.QubitAdjustment
import RecognitionPhysics.Derivation.Quantum.QubitReadout

/-!
# Uniform qubit recovery from a weak signal

The two centered readings produce a unital composite. Its trace strength
can be computed before the output adjustment. The resulting decoder
depends only on the channel, including when the scoring effects are restricted.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq O]

def alternate : Q := !![0, 1; -1, 0]

theorem strength_one (Y : Q) :
    2 * (star Y.trace * Y.trace).re = (Y * 1 * Yᴴ).trace.re +
      (qubitZ * (Y * qubitZ * Yᴴ)).trace.re +
      (qubitX * (Y * qubitX * Yᴴ)).trace.re -
      (alternate * (Y * alternate * Yᴴ)).trace.re := by
  have h : 2 * (star Y.trace * Y.trace) = (Y * 1 * Yᴴ).trace +
      (qubitZ * (Y * qubitZ * Yᴴ)).trace + (qubitX * (Y * qubitX * Yᴴ)).trace -
      (alternate * (Y * alternate * Yᴴ)).trace := by
    simp only [Matrix.mul_one, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply,star_add]
    simp [qubitZ,qubitX,alternate]
    ring
  rw [two_mul] at h ⊢
  simpa only [Complex.sub_re,Complex.add_re] using congrArg Complex.re h

theorem strength_report (K : A → Q) :
    2 * strength K = (krausReport K 1).trace.re +
      (qubitZ * krausReport K qubitZ).trace.re +
      (qubitX * krausReport K qubitX).trace.re -
      (alternate * krausReport K alternate).trace.re := by
  simp only [strength, Finset.mul_sum, strength_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, krausReport, trace_sum, Complex.re_sum]

theorem z_value (F G : Matrix O O ℂ) (a b : ℝ) (X : Matrix O O ℂ) :
    (qubitZ * target F G a b X).trace.re = cosine * ((shift F a)*X).trace.re := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [qubitZ, qubitX, target]
  ring

theorem x_value (F G : Matrix O O ℂ) (a b : ℝ) (X : Matrix O O ℂ) :
    (qubitX * target F G a b X).trace.re = cosine * ((shift G b)*X).trace.re := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [qubitZ, qubitX, target]
  ring

theorem alt_value (F G : Matrix O O ℂ) (a b : ℝ) (X : Matrix O O ℂ) :
    (alternate * target F G a b X).trace.re = 0 := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [qubitZ, qubitX, alternate, target]

theorem score_trace [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} (hk : KrausTracePreserving K)
    (F : Matrix O O ℂ) (a : ℝ) (j : Bool) :
    (shift F a * krausReport K (qubitTests j)).trace.re =
      2 * guessingSuccess K (readout j) (other j) F - 1 := by
  have hzero : (qubitTests j).trace = 0 := by
    cases j <;> simp [qubitTests, qubitZ, qubitX, trace, Fin.sum_univ_two]
  have hr : krausReport K (qubitTests j) =
      krausReport K (readout j) - krausReport K (other j) := by
    rw [← projections_sub (qubitTests j)]
    simp only [readout,other,krausReport,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
  rw [shift, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    krausReport_trace _ hk, hzero, smul_zero, sub_zero, hr, Matrix.mul_sub, trace_sub,
    Complex.sub_re, guessingSuccess, effectProbability_complement _ hk (other_density j).2]
  unfold effectProbability
  ring

/-- The proposed readout preserves trace even for arbitrary shifts. -/
theorem target_trace (F G : Matrix O O ℂ) (a b : ℝ) (X : Matrix O O ℂ) :
    (target F G a b X).trace = X.trace := by
  simp only [target, trace_add, trace_smul]
  norm_num [trace_fin_two, qubitZ, qubitX, Complex.real_smul]
  ring

theorem decoder_strength [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} (hk : KrausTracePreserving K)
    (F : Bool → Matrix O O ℂ) (a b : ℝ) (R : Fin 2 × O → Matrix (Fin 2) O ℂ)
    (hr : ∀ X, krausReport R X = target (F false) (F true) a b X) :
    strength (compose R K) = 1 + cosine * signal K F := by
  have h := strength_report (compose R K)
  simp only [report_compose] at h
  rw [hr, target_trace, krausReport_trace _ hk] at h
  rw [hr,hr,hr,z_value,x_value,alt_value,
    show (1 : Q).trace = (2 : ℂ) by simp [trace]] at h
  have h₁ := score_trace hk (F false) a false
  have h₂ := score_trace hk (F true) b true
  change (shift _ _ * krausReport K qubitZ).trace.re = _ at h₁
  change (shift _ _ * krausReport K qubitX).trace.re = _ at h₂
  rw [h₁,h₂] at h
  norm_num at h
  unfold signal
  linarith


def tangent (q : ℝ) : ℝ := (3 - cosine*q) / 4

theorem recovery [DecidableEq A] (K : A → Matrix O (Fin 2) ℂ)
    (hk : KrausTracePreserving K) :
    ∃ R : Unit × (Fin 2 × O) → Matrix (Fin 2) O ℂ, KrausTracePreserving R ∧
      ∀ (available : Bool → Set (Matrix O O ℂ)) (a c s : Bool → ℝ),
        ScoreData K qubitTests available a c s →
        Recovers K R (tangent |1 - ∑ j, (1 - s j / |c j|)|) := by
  obtain ⟨F,hF⟩ := maxima_exist K
  have hy : (krausReport K 1).PosSemidef := by
    rw [krausReport]
    exact posSemidef_sum _ (fun i _ => PosSemidef.one.mul_mul_conjTranspose_same (K i))
  have ht : (krausReport K 1).trace = 2 := by rw [krausReport_trace _ hk]; simp
  obtain ⟨R,a,b,hr,hu,hm⟩ := decoder_exists hy ht (hF false).1 (hF true).1
  obtain ⟨U,hU,h⟩ := adjusted_recovery (trace_preserving_compose hr hk)
    (by rw [report_compose,hu])
  have had := transport hr h
  refine ⟨_,had.1,?_⟩
  intro available α c s hs
  refine ⟨had.1,?_⟩
  intro d X hx P hp
  apply (had.2 d X hx P hp).trans
  rw [decoder_strength hk F a b R hm, tangent]
  linarith only [mul_le_mul_of_nonneg_left (restricted_signal hk hF hs) cosine_pos.le]

theorem uniform (D : ℝ) : Budget D (tangent |1-D|) := by
  intro A O fa fo da do' K hk
  obtain ⟨R,hr,ha⟩ := recovery K hk
  refine ⟨_,inferInstance,inferInstance,R,hr,?_⟩
  intro available a c s hs he
  rw [← he]
  exact ha _ _ _ _ hs

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal
