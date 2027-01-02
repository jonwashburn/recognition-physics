import RecognitionPhysics.Derivation.Constants.NativeNumericalRelations
import RecognitionPhysics.Derivation.Constants.ThermalCalibration

namespace RecognitionPhysics.Derivation.Constants.GoldenCoefficients

noncomputable section

open NativeNumericalRelations StrongCoupling PlanckScaleMatching
open BoltzmannConstant ThermalCalibration RSNativeUnits

/-- These are identities of the specified real numbers. -/
theorem strong_cost : alpha_s_prediction * Real.pi = 2 * J_bit_val := by
  rw [strong_coefficient.1, assigned_number.2, J_bit_eq_phi_minus]
  ring

theorem gauge_cost : alpha_s_prediction * gauge_sum_prediction = 24 * J_bit_val := by
  rw [gauge_sum_value, show alpha_s_prediction * (12 * Real.pi) =
    12 * (alpha_s_prediction * Real.pi) by ring, strong_cost]
  ring

theorem strong_length :
    alpha_s_prediction * Real.pi = 4 * lambda_rec_from_Jbit ^ 2 := by
  rw [strong_cost, ← extremum_condition, J_curv]
  ring

/-- Only the length argument of the gravity expression varies. The native
speed, action and bit normalization are fixed. On positive lengths the
coefficient ratio identifies the unconverted cost root exactly. -/
theorem strong_ratio_iff {w : ℝ} (hw : 0 < w) :
    alpha_s_prediction * Real.pi =
      4 * ((w ^ 2 * c ^ 3 / (bitNorm * hbar)) / G) ↔ w = lambda_rec_from_Jbit := by
  have h : w ^ 2 * c ^ 3 / (bitNorm * hbar) = w ^ 2 * G := by
    rw [G_eq_bitNorm_form, lambda_rec, ell0, one_pow]
    ring
  rw [h, mul_div_cancel_right₀ _ (ne_of_gt G_pos), strong_length,
    show (4 : ℝ) * lambda_rec_from_Jbit ^ 2 = 4 * w ^ 2 ↔
      w ^ 2 = lambda_rec_from_Jbit ^ 2 by constructor <;> intro he <;> linarith,
    sq_eq_sq₀ hw.le lambda_rec_from_Jbit_pos.le]

theorem strong_ratio :
    alpha_s_prediction * Real.pi =
      4 * ((lambda_rec_from_Jbit ^ 2 * c ^ 3 / (bitNorm * hbar)) / G) :=
  (strong_ratio_iff lambda_rec_from_Jbit_pos).mpr rfl

/-- The thermal coefficient is the argument of the hyperbolic cosine. -/
theorem strong_thermal :
    alpha_s_prediction * Real.pi = 2 * (Real.cosh k_R - 1) := by
  rw [strong_cost, J_bit_eq_cosh, k_R]

theorem thermal_separation :
    0.35 < k_R - alpha_s_prediction * Real.pi / 2 ∧
    k_R - alpha_s_prediction * Real.pi / 2 < 0.38 := by
  rw [strong_cost, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact two_scales_separated

/-- For positive external scales this arithmetic comparison is equivalent
to the existing thermal calibration. It constrains their product. -/
theorem thermal_fit_iff (a : ExternalCalibration) {k θ : ℝ} (hk : 0 < k) (ht : 0 < θ) :
    ThermalMatch a k θ ↔ alpha_s_prediction * Real.pi =
      2 * (Real.cosh (k * θ / a.joules_per_coh) - 1) := by
  have hn := div_pos (mul_pos hk ht) a.joules_pos
  rw [thermal_match_iff, strong_thermal]
  constructor
  · intro h
    rw [← h, mul_div_cancel_right₀ _ (ne_of_gt a.joules_pos)]
  · intro h
    have he : k_R = k * θ / a.joules_per_coh :=
      Real.cosh_strictMonoOn.injOn k_R_pos.le hn.le (by linarith)
    exact (eq_div_iff (ne_of_gt a.joules_pos)).mp he

end
end RecognitionPhysics.Derivation.Constants.GoldenCoefficients
