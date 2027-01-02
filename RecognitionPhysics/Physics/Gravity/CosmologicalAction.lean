import RecognitionPhysics.Physics.Gravity.VolumeVariation

namespace RecognitionPhysics.Physics.Gravity.CosmologicalAction

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open TraceFreeTests TraceFreeStationarity MeasureTheory Set Metric VolumeVariation

/-- The coefficient fixes the convention G + c g = 0. -/
def density (c : ℝ) (M : Coord → Mat4) (x : Coord) :=
  (ricciScalarOf M x - 2 * c) * Real.sqrt |(M x).det|

variable (g : SmoothMetric) (c : ℝ) (h : CompactSmoothVariation)

def shiftedAction (ε : ℝ) :=
  ∫ x : Coord, (density c (variedMetricRaw g h ε) x - density c g.val x)

theorem near : shiftedAction g c h =ᶠ[𝓝 0]
    (fun ε => actionDiff g h ε - (2 * c) * volumeDiff g h ε) := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_variedInv_nondeg g h
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with ε he
  rw [actionDiff, volumeDiff, ← integral_const_mul,
    ← integral_sub (densityDiff_integrable g h hd he)
      ((VolumeVariation.integrable g h hd he).const_mul (2 * c))]
  apply integral_congr_ae
  filter_upwards with x
  unfold density ehDensity ehDensityOf difference SmoothMetric.vol
  ring

theorem first_variation :
    HasDerivAt (shiftedAction g c h)
      (deriv (actionDiff g h) 0 + c * integratedTrace g h) 0 := by
  have ha := einstein_hilbert_first_variation g h
  have hv := (VolumeVariation.derivative g h).const_mul (2 * c)
  refine ((ha.sub hv).congr_of_eventuallyEq (near g c h)).congr_deriv ?_
  rw [ha.deriv]
  ring

theorem integrated_volume_iff :
    Stationary g ↔ ∀ v : CompactSmoothVariation,
      deriv (volumeDiff g v) 0 = 0 → deriv (actionDiff g v) 0 = 0 := by
  simp only [(VolumeVariation.derivative g _).deriv, mul_eq_zero, neg_eq_zero,
    show (1 / 2 : ℝ) ≠ 0 by norm_num, false_or]
  exact VolumeDirection.global_trace_iff g

end

end RecognitionPhysics.Physics.Gravity.CosmologicalAction
