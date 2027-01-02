import RecognitionPhysics.Derivation.Constants.MassCalibrationIdentity

namespace RecognitionPhysics.Derivation.Constants.MassAnchorCost

noncomputable section

open MassShape MassCalibrationRatios MassCalibrationIdentity NativeScaleCompatibility RSNativeUnits

/-- Signed deviation of the gravity ratio at a balanced pair of anchor errors. -/
def deviation (x : ℝ) := (couplingRatio - x ^ 2) / (couplingRatio + x ^ 2)

theorem equation (x : ℝ) :
    x ^ 2 * (1 + deviation x) = couplingRatio * (1 - deviation x) := by
  have hp : 0 < couplingRatio + x ^ 2 := by linarith [ratio_pos, sq_nonneg x]
  unfold deviation
  field_simp
  ring

theorem interior {x : ℝ} (hx : 0 < x) :
    0 < 1 - deviation x ∧ 0 < 1 + deviation x := by
  have hp : 0 < couplingRatio + x ^ 2 := by linarith [ratio_pos, sq_nonneg x]
  have h : -1 < deviation x ∧ deviation x < 1 := by
    rw [deviation, lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith [ratio_pos, sq_pos_of_pos hx]
  constructor <;> linarith [h.1, h.2]

theorem necessary {a : ExternalCalibration} {d : ℝ} (h : Budget a d) :
    |deviation (origin a)| ≤ d := by
  obtain ⟨hl, hu⟩ := band_iff.mp h.1
  obtain ⟨gl, gu⟩ := band_iff.mp h.2
  have hp : 0 < couplingRatio + origin a ^ 2 := by linarith [ratio_pos, sq_nonneg (origin a)]
  rw [deviation, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨by linarith [identity a, mul_le_mul_of_nonneg_left gl (sq_nonneg (origin a)),
      mul_le_mul_of_nonneg_left hu ratio_pos.le],
    by linarith [identity a, mul_le_mul_of_nonneg_left gu (sq_nonneg (origin a)),
      mul_le_mul_of_nonneg_left hl ratio_pos.le]⟩

theorem realized {a : ExternalCalibration} {x r : ℝ} (hx : 0 < x) (hr : 0 < 1 + r)
    (he : x ^ 2 * (1 + r) = couplingRatio * (1 - r))
    (ha : actionRatio a = 1 - r ∧ gravityRatio a = 1 + r) : origin a = x := by
  have hh := identity a
  rw [ha.1, ha.2, ← he] at hh
  have h := mul_right_cancel₀ hr.ne.symm hh
  nlinarith [origin_pos a]

theorem feasible_iff {x : ℝ} (hx : 0 < x) (d : ℝ) :
    (∃ a : ExternalCalibration, Budget a d ∧ origin a = x) ↔ |deviation x| ≤ d := by
  constructor
  · rintro ⟨a, hb, rfl⟩
    exact necessary hb
  · intro hd
    obtain ⟨hl, hu⟩ := interior hx
    obtain ⟨a, ha, _⟩ := unique_pair hl hu
    refine ⟨a, ?_, realized hx hu (equation x) ha⟩
    rw [Budget, ha.1, ha.2, band_iff, band_iff]
    rw [abs_le] at hd
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end

end RecognitionPhysics.Derivation.Constants.MassAnchorCost
