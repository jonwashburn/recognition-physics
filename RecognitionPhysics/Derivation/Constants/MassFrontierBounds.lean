import RecognitionPhysics.Derivation.Constants.MassFrontier

namespace RecognitionPhysics.Derivation.Constants.MassFrontierBounds

noncomputable section

open MassShape MassCalibrationRatios MassCalibrationIdentity MassBudget MassBudgetProton
open MassBudgetWinner MassFrontier NativeScaleCompatibility RSNativeUnits

theorem nominal : optimum 0 = Real.sqrt couplingRatio * protonFactor - 1 := by
  rw [optimum, min_eq_left threshold_pos.le, edgeError, edge, sub_zero, add_zero, mul_one,
    div_one]

theorem nominal_bounds : 0.21340 < optimum 0 ∧ optimum 0 < 0.21348 := by
  have hq := Real.sq_sqrt ratio_pos.le
  have hl : 1.009512 < Real.sqrt couplingRatio := by
    nlinarith [ratio_bounds.1, Real.sqrt_nonneg couplingRatio]
  have hu : Real.sqrt couplingRatio < 1.009571 := by nlinarith [ratio_bounds.2]
  rw [nominal]
  constructor
  · linarith [mul_le_mul hl.le proton_bounds.1.le (by norm_num) (Real.sqrt_nonneg _)]
  · linarith [mul_le_mul hu.le proton_bounds.2.le (by linarith [order.2.2]) (by norm_num)]

theorem exact_anchors (t : ℝ) :
    (∃ (a : ExternalCalibration) (e p m : ℤ),
      actionRatio a = 1 ∧ gravityRatio a = 1 ∧ CalibratedFit a e p m t) ↔
      Real.sqrt couplingRatio * protonFactor - 1 ≤ t := by
  have hz := achievable_iff 0 t
  rw [and_iff_right le_rfl, nominal] at hz
  rw [← hz]
  simp only [Achievable, Budget, Band, abs_nonpos_iff, sub_eq_zero, and_assoc]

end

end RecognitionPhysics.Derivation.Constants.MassFrontierBounds
