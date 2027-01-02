import RecognitionPhysics.Derivation.Quantum.QubitSaturated

/-!
# The full-access envelope is attained at the exact signal

A compact maximizer may initially give a larger score. Flagged erasure
lowers the optimum score exactly. Compressing again preserves the full
score, including its upper bound against every alternative effect.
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

theorem direct_bound {q : ℝ} {L : Branches} (h : boundedSum q L) :
    bounded q (direct L) := by
  intro F hf
  let G (i : Label) (j : Bool) := (embed i)ᴴ * F j * embed i
  have hg i j : IsBinaryEffect (G i j) := by
    refine ⟨(hf j).1.conjTranspose_mul_mul_same _,?_⟩
    simpa only [G,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,embed_same] using
      (hf j).2.conjTranspose_mul_mul_same (embed i)
  have he (j : Bool) : (F j * krausReport (direct L) (qubitTests j)).trace =
      ∑ i, (G i j * krausReport (L i) (qubitTests j)).trace := by
    simp only [krausReport,direct,Fintype.sum_prod_type,Matrix.mul_sum,trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [G,conjTranspose_mul,Matrix.mul_assoc]
    rw [trace_mul_comm (embed i)ᴴ]
    simp only [Matrix.mul_assoc]
  simpa only [score,he,Complex.re_sum,← Finset.sum_div,Finset.sum_add_distrib] using h G hg

theorem reduce_exact [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) {F : Bool → Matrix O O ℂ} (hf : Maxima K F) :
    ∃ (L : Branches) (G : Bool → Matrix Output Output ℂ),
      KrausTracePreserving (direct L) ∧ Maxima (direct L) G ∧
      signal (direct L) G = signal K F ∧ cost K ≤ cost (direct L) := by
  have hb : bounded (signal K F) K := by
    intro H hH
    rw [score_eq hk]
    exact signal_bound K hf hH
  obtain ⟨L,H,T,he,hh⟩ :=
    reduce_saturated (show admissible (signal K F) K from ⟨hk,F,fun j => (hf j).1,le_rfl⟩)
  obtain ⟨⟨hl,Y,hy,hs⟩,hc⟩ := realize he
  obtain ⟨G,hg⟩ := maxima_exist (direct L)
  have hu := direct_bound (hh hb) G (fun j => (hg j).1)
  rw [score_eq hl] at hu
  exact ⟨L,G,hl,hg,le_antisymm hu (hs.trans (signal_bound _ hg hy)),hc⟩

theorem match_signal [DecidableEq A] {q : ℝ} (hq : 0 ≤ q)
    {K : A → Matrix O (Fin 2) ℂ} (h : admissible q K) :
    ∃ (L : Branches) (G : Bool → Matrix Output Output ℂ),
      KrausTracePreserving (direct L) ∧ Maxima (direct L) G ∧
      signal (direct L) G = q ∧ cost K ≤ cost (direct L) := by
  obtain ⟨hk,H,hH,hr⟩ := h
  obtain ⟨F,hF⟩ := maxima_exist K
  obtain ⟨p,hp,hu,he⟩ := fraction hq (hr.trans (signal_bound K hF hH))
  have ht := erase_tp O hp hu
  have hd := trace_preserving_compose ht hk
  obtain ⟨L,G,hl,hg,hs,hc⟩ := reduce_exact hd (flag_maxima hk hp hu hF)
  rw [flag_signal hk hp hu,he] at hs
  obtain ⟨R,hR⟩ := (saddle hd).1
  exact ⟨L,G,hl,hg,hs,le_trans ((least_cost hk).1.2
    ⟨_,inferInstance,inferInstance,compose R (erase O p),transport ht hR⟩) hc⟩

theorem exact_twelve {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ (L : Branches) (F : Bool → Matrix Output Output ℂ),
      KrausTracePreserving (direct L) ∧ Maxima (direct L) F ∧
      signal (direct L) F = q ∧ cost (direct L) = fullOptimum (1-q) := by
  obtain ⟨K,G,T,h⟩ := (test_iff_full hq hu).mpr (le_refl _)
  obtain ⟨hk,hc⟩ := realize h
  obtain ⟨L,F,hl,hf,hs,he⟩ := match_signal hq hk
  refine ⟨L,F,hl,hf,hs,le_antisymm ?_ (hc.trans he)⟩
  exact (test_iff_full hq hu).mp (test_of_channel ⟨hl,F,fun j => (hf j).1,hs.ge⟩)

/-- A proposed numerical law on the entire signal interval. -/
def ExactCurve (f : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → q ≤ 1 → f q = fullOptimum (1-q)

theorem exact_curve_iff (f : ℝ → ℝ) :
    ExactCurve f ↔ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      test q (f q) ∧ ∀ t : ℝ, test q t → t ≤ f q := by
  constructor
  · intro h q hq hu
    rw [h _ hq hu]
    exact ⟨(test_iff_full hq hu).mpr le_rfl, fun _ => (test_iff_full hq hu).mp⟩
  · intro h q hq hu
    obtain ⟨hl,hg⟩ := h q hq hu
    exact le_antisymm ((test_iff_full hq hu).mp hl)
      (hg _ ((test_iff_full hq hu).mpr le_rfl))

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
