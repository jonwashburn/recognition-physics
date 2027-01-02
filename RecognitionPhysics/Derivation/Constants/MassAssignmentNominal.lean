import RecognitionPhysics.Derivation.Constants.MassAssignmentCommon

namespace RecognitionPhysics.Derivation.Constants.MassAssignmentNominal

noncomputable section

open MassCalibrationRatios MassAssignment MassAssignmentBounds ElectronScaleTest
open NativeScaleCompatibility RSNativeUnits

theorem exact_value {a : ExternalCalibration} (ha : Budget a 0) :
    electronRatio a = Real.sqrt fixedRatio := by
  have hp : 0 < electronRatio a := by
    rw [coordinate]
    exact mul_pos (origin_pos a) (zpow_pos phi_pos _)
  have hf := (exact_feasibility hp 0).mp ⟨a, ha, rfl⟩
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at hf
  rw [hf, Real.sqrt_sq hp.le]

theorem nominal_bounds :
    3.75e22 < Real.sqrt fixedRatio - 1 ∧ Real.sqrt fixedRatio - 1 < 3.77e22 := by
  have hs := Real.sq_sqrt fixed_pos.le
  have hp := Real.sqrt_nonneg fixedRatio
  constructor <;> nlinarith [ratio_bounds.1, ratio_bounds.2]

theorem nominal_iff (t : ℝ) : Fixed 0 t ↔ Real.sqrt fixedRatio - 1 ≤ t := by
  constructor
  · rintro ⟨a, p, m, ha, hf⟩
    have he := ((assigned_fit _ _ _ _).mp hf).1
    rw [exact_value ha, MassShape.band_iff] at he
    linarith [he.2]
  · intro ht
    have hp := Real.sqrt_pos.mpr fixed_pos
    have hv := large_fit hp (show 1 ≤ t by linarith [nominal_bounds.1]) (by linarith)
    refine witness_of_fit hp hv ?_
    rw [Real.sq_sqrt fixed_pos.le, sub_self, abs_zero, zero_mul]

end

end RecognitionPhysics.Derivation.Constants.MassAssignmentNominal
