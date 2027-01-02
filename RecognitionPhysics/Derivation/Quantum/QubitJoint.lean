import RecognitionPhysics.Derivation.Quantum.QubitAxis

/-!
# The two tests constrain the same limiting state
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]


theorem components {T : Q} {f t : ℝ} (h : SpectrumData T f t) :
    (qubitZ*T).trace.re^2 + (qubitX*T).trace.re^2 ≤ (2*t-1)^2 := by
  have hd := congrArg Complex.re h.det
  have ht := congrArg Complex.re h.density.2
  have hm (i j : Fin 2) : star (T i j) = T j i := h.density.1.isHermitian.apply j i
  have hi (i : Fin 2) : (T i i).im = 0 := by
    have e := congrArg Complex.im (hm i i)
    rw [Complex.star_def,Complex.conj_im] at e
    linarith
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [trace_fin_two,det_fin_two,qubitZ,qubitX,← hm 0 1,hi] at hd ht ⊢
  nlinarith only [hd,congrArg (fun z : ℝ => z^2) ht,sq_nonneg (T 0 1).im]

theorem directions {x z d : ℝ} (hd : 0 ≤ d) (h : z^2+x^2 ≤ d^2) :
    ∃ k l : ℝ, |z| = k*d ∧ |x| = l*d ∧ 0 ≤ k ∧ 0 ≤ l ∧ k^2+l^2 ≤ 1 := by
  rcases hd.eq_or_lt with he|hp
  · subst d
    have hz : z = 0 := by nlinarith [sq_nonneg x]
    have hx : x = 0 := by nlinarith [sq_nonneg z]
    exact ⟨0,0,by simp [hz],by simp [hx],le_rfl,le_rfl,by norm_num⟩
  refine ⟨|z|/d,|x|/d,(div_mul_cancel₀ _ hp.ne').symm,(div_mul_cancel₀ _ hp.ne').symm,
    div_nonneg (abs_nonneg _) hd,div_nonneg (abs_nonneg _) hd,?_⟩
  rw [div_pow,div_pow,sq_abs,sq_abs,←add_div]
  exact (div_le_iff₀ (pow_pos hp 2)).mpr (by rwa [one_mul])

def bias (K : A → Matrix O (Fin 2) ℂ) (F : Bool → Matrix O O ℂ) (j : Bool) :=
  2 * guessingSuccess K (readout j) (other j) (F j) - 1

theorem bias_score [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} {F : Bool → Matrix O O ℂ}
    (hk : KrausTracePreserving K) (hF : Maxima K F) (j : Bool) :
    0 ≤ bias K F j ∧ (qubitTests j * pull K (F j)).trace.re = bias K F j := by
  constructor
  · have h : IsBinaryEffect (1-F j) := ⟨(hF j).1.2,by rw [sub_sub_cancel];exact (hF j).1.1⟩
    have hi := (hF j).2 _ h
    rw [complement_score hk] at hi
    unfold bias
    linarith
  rw [trace_mul_comm,pull_dual]
  simpa [WeakSignal.shift,bias] using WeakSignal.score_trace hk (F j) 0 j

theorem joint {t f z x k l η : ℝ} (h : 1/2 ≤ t) (hf : t^2 ≤ f)
    (hu : k^2+l^2 ≤ 1) (hη : 0 ≤ η) (hc : η*cosine*2 ≤ z+x)
    (hz : t^2*(1-t)^2 * z^2 - (2*t-1)*(1-t)^2 * k * z ≤ (f-t^2)*(f-(1-t)^2))
    (hx : t^2*(1-t)^2 * x^2 - (2*t-1)*(1-t)^2 * l * x ≤ (f-t^2)*(f-(1-t)^2)) :
    t^2*(1-t)^2 * η^2 - (2*t-1)*(1-t)^2 * η ≤ 2*((f-t^2)*(f-(1-t)^2)) := by
  let r := Real.sqrt (z^2+x^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = z^2 + x^2 := Real.sq_sqrt (by positivity)
  have hs : k*z+l*x ≤ r := by
    have hm := mul_le_mul_of_nonneg_right hu (show 0 ≤ z^2+x^2 by positivity)
    nlinarith only [he,hr,hm,sq_nonneg (k*x-l*z)]
  have hηr : η ≤ r := by
    have hm := pow_le_pow_left₀ (show 0 ≤ η*cosine*2 by have := cosine_pos; positivity) hc 2
    rw [mul_pow,mul_pow,show cosine^2 = 1/2 from (sq _).trans cosine_sq] at hm
    nlinarith only [hm,he,hr,sq_nonneg (z-x)]
  let a := t^2*(1-t)^2
  let b := (2*t-1)*(1-t)^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := mul_nonneg (by linarith) (sq_nonneg _)
  have hl : a*r^2 - b*r ≤ 2*((f-t^2)*(f-(1-t)^2)) := by
    rw [he]
    unfold a b
    dsimp [b] at hb
    nlinarith only [hz,hx,mul_le_mul_of_nonneg_left hs hb]
  change a*η^2 - b*η ≤ _
  by_cases he' : a*η ≤ b
  · have hm : 0 ≤ (f-t^2)*(f-(1-t)^2) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith only [hm,mul_le_mul_of_nonneg_right he' hη]
  have hg : 0 ≤ a*r+a*η-b := by linarith only [mul_nonneg ha hr,he']
  nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hηr) hg]

theorem constraint [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} {η : ℝ}
    (hη : 0 ≤ η) (ha : admissible (η*cosine) K) :
    ∃ t : ℝ, 1/2 ≤ t ∧ t^2 ≤ 1-cost K ∧
      t^2*(1-t)^2*η^2 - (2*t-1)*(1-t)^2*η ≤
      2*((1-cost K-t^2)*(1-cost K-(1-t)^2)) := by
  obtain ⟨hk,G,hG,hs⟩ := ha
  obtain ⟨F,hF⟩ := maxima_exist K
  obtain ⟨T,ht,hl⟩ := (saddle hk).2
  obtain ⟨t,h⟩ := spectrum_data hk ht (f := 1-cost K) (@hl)
  obtain ⟨k,l,hk',hl',hkn,hln,hu⟩ := directions (by linarith [h.half]) (components h)
  have hz := bias_score hk hF false
  have hx := bias_score hk hF true
  have hm := hs.trans (signal_bound K hF hG)
  refine ⟨t,h.half,h.square,joint (z := bias K F false) (x := bias K F true) h.half h.square
    hu hη ?_ ?_ ?_⟩
  · unfold signal at hm
    unfold bias
    linarith only [hm]
  · exact signed_score hk h (@hl) (hF false).1 (qubitTests_hermitian false)
      (by simp [qubitTests,qubitZ,trace_fin_two]) (by simp [qubitTests,qubitZ,det_fin_two])
      hk' hkn (by nlinarith [sq_nonneg l]) hz.1 hz.2
  exact signed_score hk h (@hl) (hF true).1 (qubitTests_hermitian true)
    (by simp [qubitTests,qubitX,trace_fin_two]) (by simp [qubitTests,qubitX,det_fin_two])
    hl' hln (by nlinarith [sq_nonneg k]) hx.1 hx.2

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
