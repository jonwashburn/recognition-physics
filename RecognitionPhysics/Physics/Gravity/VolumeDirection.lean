import RecognitionPhysics.Physics.Gravity.TraceFreeStationarity

namespace RecognitionPhysics.Physics.Gravity.VolumeDirection

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open TraceFreeStationarity TraceFreeTests EinsteinFactor MeasureTheory

variable (g : SmoothMetric)

/-- A pure scaling of the inverse metric by a smooth compact test function. -/
def scaleTest (φ : Coord → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : CompactSmoothVariation where
  val x := φ x • g.inv x
  symm x := by rw [Matrix.transpose_smul, g.inv_symm]
  smooth := hs.smul g.inv_smooth
  compactSupport := hk.smul_right

theorem exists_test :
    ∃ h : CompactSmoothVariation, integratedTrace g h ≠ 0 := by
  by_contra! hz
  have hc : Continuous (fun x => 4 * g.vol x) := continuous_const.mul g.vol_smooth.continuous
  have he : 4 * g.vol 0 = 0 := by
    refine eq_zero_of_integral_mul_eq_zero hc (fun φ hs hk => ?_) 0
    rw [← hz (scaleTest g φ hs hk), integratedTrace]
    apply integral_congr_ae
    filter_upwards with x
    simp only [scaleTest, pair_smul, metric_pair]
    ring
  exact (mul_ne_zero (by norm_num) (g.vol_ne_zero 0)) he

theorem global_trace_iff :
    Stationary g ↔ ∀ h : CompactSmoothVariation,
      integratedTrace g h = 0 → deriv (actionDiff g h) 0 = 0 := by
  constructor
  · intro hs h hz
    obtain ⟨c, hc, _⟩ := (stationary_iff g).mp hs
    rw [action_of_constant g (c := c) hc, hz, mul_zero]
  · intro hs h hh
    apply hs h
    simp [integratedTrace, show ∀ x, pair (g.val x) (h.val x) = 0 from hh]

/-- Once all volume-preserving directions vanish, any one test with a nonzero
    integrated trace detects the entire remaining constant. -/
theorem one_more (h : CompactSmoothVariation) (ht : integratedTrace g h ≠ 0) :
    IsStationaryEH g ↔ Stationary g ∧ deriv (actionDiff g h) 0 = 0 := by
  constructor
  · exact fun hs => ⟨fun v _ => hs v, hs h⟩
  · rintro ⟨hs, he⟩ v
    obtain ⟨c, hc, _⟩ := (stationary_iff g).mp hs
    rw [action_of_constant g (c := c) hc] at he
    rw [action_of_constant g (c := c) hc, (mul_eq_zero.mp he).resolve_right ht, zero_mul]

end

end RecognitionPhysics.Physics.Gravity.VolumeDirection
