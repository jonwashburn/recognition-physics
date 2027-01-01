import RecognitionPhysics.Derivation.Constants.BoltzmannConstant
import RecognitionPhysics.Derivation.Constants.PlanckScaleMatching
import RecognitionPhysics.Derivation.Constants.CalibrationIdentification

namespace RecognitionPhysics.Derivation.Constants.ThermalCalibration

open BoltzmannConstant PlanckScaleMatching RSNativeUnits CalibrationIdentification

noncomputable section

theorem two_scales_separated :
    0.35 < k_R - J_bit_val ∧ k_R - J_bit_val < 0.38 := by
  obtain ⟨hk, hk1⟩ := k_R_bounds
  obtain ⟨hj, hj1⟩ := J_bit_bounds
  constructor <;> linarith

theorem logarithmic_scale_ne_cost : Constants.J_bit ≠ Cost.Jcost Constants.phi := by
  rw [← k_R_eq_J_bit, ← J_eq_Jcost]
  change k_R ≠ J_bit_val
  linarith [two_scales_separated.1]

theorem distinct_length_numbers :
    lambda_rec_from_Jbit < 0.25 ∧ 1.664 < lambda_rec_SI / ell_P := by
  constructor
  · unfold lambda_rec_from_Jbit
    have h : 0 ≤ J_bit_val / 2 := by linarith [J_bit_bounds.1]
    nlinarith [J_bit_bounds.2, Real.sq_sqrt h]
  · rw [lambda_rec_over_ell_P]
    have h := (abs_lt.mp two_sqrt_log_two_approx).1
    linarith

def ThermalMatch (a : ExternalCalibration) (k θ : ℝ) : Prop :=
  ∀ t : ℝ, to_joules a (k_R * t) = k * (θ * t)

theorem thermal_match_iff (a : ExternalCalibration) (k θ : ℝ) :
    ThermalMatch a k θ ↔ k_R * a.joules_per_coh = k * θ := by
  constructor
  · intro h
    simpa [to_joules] using h 1
  · intro h t
    rw [to_joules, ← mul_assoc k θ t, ← h]
    ring

theorem unique_temperature_scale (a : ExternalCalibration) {k : ℝ} (hk : 0 < k) :
    ∃! θ : ℝ, 0 < θ ∧ ThermalMatch a k θ := by
  have hE := a.joules_pos
  have hR := k_R_pos
  refine ⟨k_R * a.joules_per_coh / k, ⟨by positivity, ?_⟩, ?_⟩
  · rw [thermal_match_iff, mul_div_cancel₀ _ hk.ne.symm]
  · rintro θ ⟨_, h⟩
    rw [eq_div_iff hk.ne.symm, mul_comm]
    exact ((thermal_match_iff a k θ).mp h).symm

theorem scale_tradeoff (a : ExternalCalibration) {k θ r : ℝ} (hr : 0 < r) :
    ThermalMatch a (r * k) (θ / r) ↔ ThermalMatch a k θ := by
  rw [thermal_match_iff, thermal_match_iff, show r * k * (θ / r) = k * θ by field_simp]

theorem coefficient_unidentified (a : ExternalCalibration) {k j : ℝ} (hk : 0 < k) (hj : 0 < j)
    (hne : k ≠ j) :
    ∃ θ φ : ℝ, 0 < θ ∧ 0 < φ ∧ θ ≠ φ ∧ ThermalMatch a k θ ∧ ThermalMatch a j φ := by
  obtain ⟨θ, ⟨hθ, ht⟩, _⟩ := unique_temperature_scale a hk
  obtain ⟨φ, ⟨hφ, hp⟩, _⟩ := unique_temperature_scale a hj
  refine ⟨θ, φ, hθ, hφ, ?_, ht, hp⟩
  rintro rfl
  rw [thermal_match_iff] at ht hp
  exact hne (mul_right_cancel₀ hθ.ne.symm (ht.symm.trans hp))

theorem unique_thermal_calibration {s k θ : ℝ} (hs : 0 < s) (hk : 0 < k) (hθ : 0 < θ) :
    ∃! a : ExternalCalibration, a.seconds_per_tick = s ∧ ThermalMatch a k θ := by
  have hR := k_R_pos
  let a := calibrated s (k * θ / k_R) hs (by positivity)
  have ha : ThermalMatch a k θ := by
    rw [thermal_match_iff]
    exact mul_div_cancel₀ _ hR.ne.symm
  refine ⟨a, ⟨rfl, ha⟩, ?_⟩
  rintro b ⟨hb, hm⟩
  rw [thermal_match_iff] at hm ha
  exact calibration_ext hb (mul_left_cancel₀ hR.ne.symm (hm.trans ha.symm))

end

end RecognitionPhysics.Derivation.Constants.ThermalCalibration
