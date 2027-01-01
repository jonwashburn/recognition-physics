import RecognitionPhysics.Derivation.Constants.AlphaInputIntervals
import RecognitionPhysics.Derivation.Constants.AlphaPrecision
import RecognitionPhysics.Derivation.Constants.GravitationalConstant
import RecognitionPhysics.Derivation.Constants.ElectronRung
import RecognitionPhysics.Derivation.Constants.StrongCoupling
import RecognitionPhysics.Derivation.Constants.KDisplayCore

namespace RecognitionPhysics.Derivation.Constants.NativeNumericalRelations

open PhiLadder ElectronRung StrongCoupling GravitationalConstant AlphaInputIntervals

theorem precision_gap :
    AlphaPrecision.gap_correction w8_from_eight_tick AlphaPrecision.alpha_seed = alphaInv := by
  have hs : AlphaPrecision.alpha_seed = alpha_seed := by
    rw [AlphaPrecision.alpha_seed, alpha_seed]
    ring
  rw [AlphaPrecision.gap_correction, hs, alphaInv, f_gap, neg_div]

theorem precision_scale :
    AlphaPrecision.curvature_correction = E_coh ∧ E_coh = hbar := by
  constructor
  · rw [AlphaPrecision.curvature_correction, E_coh, cLagLock, ← Real.rpow_intCast phi]
    norm_num
  · simp only [hbar_action_identity, tau0, tick, mul_one]

theorem gravity_coefficient : G_rs = G := by
  have he : hbar = (phi ^ (5 : ℕ))⁻¹ := by
    rw [← precision_scale.2, ← precision_scale.1, AlphaPrecision.curvature_correction, zpow_neg]
    rfl
  rw [G_rs, G_eq_bitNorm_form, lambda_rec, ell0, c, he]
  have hp := phi_pos
  have hb := bitNorm_pos
  field_simp

theorem gravity_interval : 3.999933 < G_rs ∧ G_rs < 3.999934 := by
  rw [G_rs, phi_fifth_eq, lt_div_iff₀ bitNorm_pos, div_lt_iff₀ bitNorm_pos]
  constructor <;> linarith [phi_bracket_tight.1, phi_bracket_tight.2,
    bitNorm_bounds.1, bitNorm_bounds.2]

theorem assigned_number :
    electronAssignment = phi ^ (-3 : ℤ) ∧ electronAssignment = 2 * phi - 3 := by
  have h : electronAssignment = phi ^ (-3 : ℤ) := by
    rw [electronAssignment_spec.2, ← precision_scale.1, AlphaPrecision.curvature_correction,
      ← zpow_add₀ phi_ne_zero]
    rfl
  refine ⟨h, ?_⟩
  rw [h, zpow_neg]
  change (phi ^ (3 : ℕ))⁻¹ = _
  apply inv_eq_of_mul_eq_one_right
  rw [phi_cubed_eq]
  linear_combination 4 * phi_sq_eq

theorem strong_coefficient :
    alpha_s_prediction * Real.pi = electronAssignment ∧
    alpha_s_prediction * gauge_sum_prediction = 12 * electronAssignment := by
  have h : alpha_s_prediction * Real.pi = electronAssignment := by
    rw [alpha_s_prediction, div_mul_cancel₀ _ Real.pi_ne_zero, assigned_number.1]
  exact ⟨h, by rw [gauge_sum_value, ← h]; ring⟩

theorem strong_interval :
    0.07514277104 < alpha_s_prediction ∧ alpha_s_prediction < 0.07514277106 := by
  constructor <;> rw [← mul_lt_mul_iff_left₀ Real.pi_pos, strong_coefficient.1,
    assigned_number.2] <;> linarith [phi_bracket_tight.1, phi_bracket_tight.2,
    Real.pi_gt_d20, Real.pi_lt_d20]

theorem gauge_interval :
    37.69911184307 < gauge_sum_prediction ∧ gauge_sum_prediction < 37.69911184308 := by
  rw [gauge_sum_value]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem display_interval :
    1.63212565131 < RSUnits.K_gate_ratio ∧ RSUnits.K_gate_ratio < 1.63212565133 := by
  have hp : 0 < 4 * Real.log phi := by linarith [log_phi_interval.1]
  rw [RSUnits.K_gate_ratio, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [log_phi_interval.1, log_phi_interval.2, Real.pi_gt_d20, Real.pi_lt_d20]

end RecognitionPhysics.Derivation.Constants.NativeNumericalRelations
