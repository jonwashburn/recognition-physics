import RecognitionPhysics.Derivation.Quantum.QubitDampingExact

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

/-- The sign comparing damping to the high-signal edge of the labelled polygon. -/
def wedge (t : ℝ) := (2-2*cosine) * (t^3*(2-t^2)) * (1+t) - (1+t-t^2)

theorem cosine_bracket : 707/1000 < cosine ∧ cosine < 7072/10000 := by
  constructor <;> nlinarith [cosine_sq,cosine_pos]

theorem increasing : StrictMonoOn wedge (Set.Icc (1/2) 1) := by
  intro s hs t ht hst
  obtain ⟨ha,hb⟩ := hs
  obtain ⟨hc,hd⟩ := ht
  have hx : 0 < s := by linarith
  have hy : 0 < t := by linarith
  have hp : 0 < 2-2*cosine := by linarith only [cosine_bracket.2]
  have hs3 : s^3 ≤ s := by nlinarith [mul_nonneg hx.le (show 0 ≤ 1-s^2 by nlinarith)]
  have hz : 0 ≤ (t^2+t*s+s^2)*(2-t^2)-s^3*(t+s) := by
    have hw := mul_le_mul_of_nonneg_right hs3 (show 0 ≤ t+s by positivity)
    have hh := mul_nonneg (show 0 ≤ t^2+t*s+s^2 by positivity) (show 0 ≤ 1-t^2 by nlinarith)
    nlinarith only [hw,hh,sq_nonneg t]
  have hv : s^3*(2-s^2) ≤ t^3*(2-t^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hst.le) hz]
  have hs0 : 0 < 2-s^2 := by nlinarith
  have hw : 1+t-t^2 ≤ 1+s-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hst.le) (show 0 ≤ s+t-1 by linarith)]
  have hj : (2-2*cosine)*(s^3*(2-s^2))*(1+s) < (2-2*cosine)*(t^3*(2-t^2))*(1+t) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv hp.le) (by positivity : 0 ≤ 1+t))
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  unfold wedge
  linarith only [hj,hw]

theorem crossing_exists :
    ∃ s ∈ Set.Ioo (940/1000) (942/1000), wedge s = 0 := by
  have h1 : wedge (940/1000) < 0 := by unfold wedge; linarith only [cosine_bracket.1]
  have h2 : 0 < wedge (942/1000) := by unfold wedge; linarith only [cosine_bracket.2]
  exact intermediate_value_Ioo (by norm_num : (940:ℝ)/1000 ≤ 942/1000)
    (show Continuous wedge by unfold wedge; fun_prop).continuousOn ⟨h1,h2⟩

theorem factor (h : Cubic q t) :
    ((2-2*cosine) * error t - (1-q))*t^3 = (1-t)*wedge t := by
  unfold wedge error weight
  linear_combination h.cube

theorem positive_iff (h : Cubic q t) (hu : q < 1) :
    (1-q)/(2-2*cosine) < error t ↔ 0 < wedge t := by
  have hs : t < 1 := h.limit.lt_of_ne (by
    intro he
    have ha := h.cube
    rw [he] at ha
    linarith)
  have hc : 0 < 2-2*cosine := by linarith only [cosine_bracket.2]
  rw [div_lt_iff₀ hc,mul_comm (error t),← sub_pos,
    ← mul_pos_iff_of_pos_right (pow_pos h.pos 3),factor h,mul_pos_iff_of_pos_left (sub_pos.mpr hs)]

theorem above_edge {s : ℝ} (hs : s ∈ Set.Ioo (940/1000) (942/1000))
    (hz : wedge s = 0) (h : Cubic q t) (hu : q < 1) :
    (1-q)/(2-2*cosine) < error t ↔ s < t := by
  have hx : s ∈ Set.Icc (1/2) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have ht : t ∈ Set.Icc (1/2) 1 := by
    have hw := h.weight_le
    unfold weight at hw
    exact ⟨by nlinarith [h.pos],h.limit⟩
  rw [positive_iff h hu,← hz,increasing.lt_iff_lt hx ht]

/-- The full-access problem for arbitrary channels strictly exceeds the
high-signal labelled edge throughout this interval. -/
theorem obstruction {D : ℝ} (hl : 0 < D) (hu : D ≤ 7/100) :
    D/(2-2*cosine) < fullOptimum D := by
  obtain ⟨t,h⟩ := root (show 0 ≤ 1-D by linarith) (by linarith)
  obtain ⟨s,hs,hz⟩ := crossing_exists
  have ht : 942/1000 < t := by
    let r : ℝ := 942/1000
    have hr : 0 < r := by norm_num [r]
    have hj : r ≤ 1 := by norm_num [r]
    have hh := h.pos
    have hb : (1-D)*(r^2+r*t+t^2) - 2*(r+t) < 0 := by
      have hm : r^2+r*t+t^2 ≤ 2*(r+t)-r := by nlinarith [h.limit]
      nlinarith [show 0 ≤ r^2+r*t+t^2 by positivity]
    have he : 0 < (r-t)*((1-D)*(r^2+r*t+t^2) - 2*(r+t)) := by
      have hv : 0 < (1-D)*r^3-(2*r^2-1) := by unfold r; linarith
      linarith only [h.cube,hv]
    exact sub_neg.mp (neg_of_mul_pos_left he hb.le)
  have he := (above_edge hs hz h (by linarith)).mpr (hs.2.trans ht)
  rw [sub_sub_cancel] at he
  exact he.trans_le (all_effects h)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
