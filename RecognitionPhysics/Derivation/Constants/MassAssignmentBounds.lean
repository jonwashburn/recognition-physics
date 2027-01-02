import RecognitionPhysics.Derivation.Constants.MassAssignment

namespace RecognitionPhysics.Derivation.Constants.MassAssignmentBounds

noncomputable section

open MassShape MassTriplet MassCalibrationRatios MassTargetCeiling MassAssignment
open ElectronScaleTest RSNativeUnits

/-- The public electron assignment is fixed. The other two indices are unrestricted. -/
def Fixed (d t : ℝ) : Prop :=
  ∃ (a : ExternalCalibration) (p m : ℤ), Budget a d ∧ CalibratedFit a 2 p m t

theorem witness_of_fit {d t z : ℝ} {i j : ℤ} (hz : 0 < z) (h : Fit z i j t)
    (hd : |fixedRatio - z ^ 2| ≤ d * (fixedRatio + z ^ 2)) : Fixed d t := by
  obtain ⟨a, ha, he⟩ := (exact_feasibility hz d).mpr hd
  refine ⟨a, i + 2 + 16, j + 2 + 11, ha, ?_⟩
  rw [assigned_fit, he, show i + 2 + 16 - 2 - 16 = i by omega,
    show j + 2 + 11 - 2 - 11 = j by omega]
  exact h

theorem large_fit {z t : ℝ} (hz : 0 < z) (ht : 1 ≤ t) (hu : z ≤ 1 + t) :
    Fit z (-1) 0 t := by
  have hf := mul_pos hz (show 0 < lowerFactor by linarith [factor_bounds.1])
  have hfz := mul_le_mul_of_nonneg_left (show lowerFactor ≤ 1 by
    linarith [factor_bounds.2]) hz.le
  have hm := mul_pos hz order.1
  have hmz := mul_le_mul_of_nonneg_left order.2.1.le hz.le
  rw [Fit, mul_assoc _ protonFactor, ← lowerFactor, zpow_zero, mul_one,
    band_iff, band_iff, band_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem fixed_iff (d t : ℝ) :
    Fixed d t ↔ 0 ≤ d ∧ floorError ≤ t ∧
      fixedRatio - cap t ^ 2 ≤ d * (fixedRatio + cap t ^ 2) := by
  constructor
  · rintro ⟨a, p, m, ha, hf⟩
    have hd : 0 ≤ d := (abs_nonneg _).trans ha.1
    have he : 0 < electronRatio a := by
      rw [coordinate]
      exact mul_pos (origin_pos a) (zpow_pos phi_pos _)
    have hc := upper ((assigned_fit a p m t).mp hf)
    have hs := pow_le_pow_left₀ he.le hc 2
    have hx := (exact_feasibility he d).mp ⟨a, ha, rfl⟩
    refine ⟨hd, free_lower hf, ?_⟩
    linarith [le_abs_self (fixedRatio - electronRatio a ^ 2), mul_le_mul_of_nonneg_left hs hd]
  · rintro ⟨hd, ht, hc⟩
    obtain ⟨hz, i, j, hf⟩ := attains ht
    rcases le_or_gt (cap t ^ 2) fixedRatio with hl | hl
    · rw [← abs_of_nonneg (sub_nonneg.mpr hl)] at hc
      exact witness_of_fit hz hf hc
    · have hu := (band_iff.mp hf.1).2
      have hp := Real.sqrt_pos.mpr fixed_pos
      have hs := Real.sq_sqrt fixed_pos.le
      have he : Real.sqrt fixedRatio ≤ cap t := by nlinarith
      have hb : 2 < Real.sqrt fixedRatio := by nlinarith [ratio_bounds.1]
      refine witness_of_fit hp (large_fit hp (by linarith) (he.trans hu)) ?_
      rw [hs, sub_self, abs_zero]
      exact mul_nonneg hd (add_pos fixed_pos fixed_pos).le

theorem minimum_anchor {t : ℝ} (ht : floorError ≤ t) (d : ℝ) :
    Fixed d t ↔ max 0 ((fixedRatio - cap t ^ 2) / (fixedRatio + cap t ^ 2)) ≤ d := by
  have hp : 0 < fixedRatio + cap t ^ 2 := by linarith [fixed_pos, sq_nonneg (cap t)]
  rw [fixed_iff, max_le_iff, div_le_iff₀ hp, and_iff_right ht]

end

end RecognitionPhysics.Derivation.Constants.MassAssignmentBounds
