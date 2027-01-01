import RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant

namespace RecognitionPhysics.Derivation.Constants.ElectronRungExclusion

open Derivation NormalizationCalibration ElectronRung ExternalAnchors ElectronGravityInvariant

noncomputable section

def rungCoupling (r : ℤ) := coupling G (massOnRung E_coh r) hbar 1

def relativeError (x : ℝ) (r : ℤ) := |rungCoupling r - x| / x

theorem rung_formula (r : ℤ) :
    rungCoupling r = phi ^ (r + r) / bitNorm := by
  have hh := hbar_pos
  have hb := bitNorm_pos
  have he : E_coh = hbar := by simp only [hbar, tau0, tick, mul_one, E_coh]
  rw [rungCoupling, coupling, massOnRung, he, G_eq_bitNorm_form, lambda_rec,
    ell0, c, zpow_add₀ phi_ne_zero]
  field_simp

theorem rung_increasing : StrictMono rungCoupling := by
  intro i j hij
  rw [rung_formula, rung_formula]
  exact div_lt_div_of_pos_right (zpow_right_strictMono₀ one_lt_phi (by omega)) bitNorm_pos

set_option maxHeartbeats 800000 in
theorem adjacent_intervals :
    rungCoupling (-107) < 0.683e-45 ∧
      1.7853e-45 < rungCoupling (-106) ∧ rungCoupling (-106) < 1.7855e-45 := by
  obtain ⟨hl, hu⟩ := PhiLadder.phi_inv_bracket_tight
  have hl2 : (0.61803398 : ℝ) < phi⁻¹ := by linarith
  have hu2 : phi⁻¹ < (0.618034 : ℝ) := by linarith
  have hp := (inv_pos.mpr phi_pos).le
  have hi : phi ^ (-214 : ℤ) < 1.891e-45 := by
    rw [zpow_neg, ← inv_zpow]
    change phi⁻¹ ^ (214 : ℕ) < _
    exact lt_of_le_of_lt (pow_le_pow_left₀ hp hu2.le _) (by norm_num)
  have hj : 4.95014e-45 < phi ^ (-212 : ℤ) ∧ phi ^ (-212 : ℤ) < 4.95022e-45 := by
    rw [zpow_neg, ← inv_zpow]
    change _ < phi⁻¹ ^ (212 : ℕ) ∧ phi⁻¹ ^ (212 : ℕ) < _
    exact ⟨lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hl2.le _),
      lt_of_le_of_lt (pow_le_pow_left₀ hp hu2.le _) (by norm_num)⟩
  rw [rung_formula, rung_formula, div_lt_iff₀ bitNorm_pos, lt_div_iff₀ bitNorm_pos,
    div_lt_iff₀ bitNorm_pos]
  obtain ⟨hb, hc⟩ := bitNorm_bounds
  norm_num only [show (-107 : ℤ) + -107 = -214 by norm_num,
    show (-106 : ℤ) + -106 = -212 by norm_num]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem best_rung {x : ℝ} (hl : 1.7516e-45 < x) (hu : x < 1.7520e-45) :
    (0.019 < relativeError x (-106) ∧ relativeError x (-106) < 0.0194) ∧
    ∀ m : ℤ, m ≠ -106 → relativeError x (-106) < relativeError x m := by
  obtain ⟨hi, hj, hk⟩ := adjacent_intervals
  have hx : 0 < x := by linarith
  have hs : 0 < rungCoupling (-106) - x := by linarith
  constructor
  · rw [relativeError, abs_of_pos hs, lt_div_iff₀ hx, div_lt_iff₀ hx]
    constructor <;> linarith
  · intro m hm
    rw [relativeError, relativeError, abs_of_pos hs, div_lt_div_iff_of_pos_right hx]
    rcases lt_or_gt_of_ne hm with h | h
    · have hp := rung_increasing.monotone (show m ≤ -107 by omega)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · have hp := rung_increasing h
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem no_choice_of_rung (r : ℤ) (a : RSNativeUnits.ExternalCalibration)
    (hG : within3Sigma (G * gravitation a) G_SI G_SI_uncertainty)
    (hl : hbar_SI ≤ hbar * action a) (hu : hbar * action a ≤ h_SI / (2 * Real.pi)) :
    RSNativeUnits.to_kg a (massOnRung E_coh r) ≠ electron_mass_kg := by
  intro hm
  have h := reference_interval hG hl hu
  rw [← hm, show c_SI = c_codata from rfl, calibration_cancels] at h
  obtain ⟨hb, hm⟩ := best_rung h.1 h.2
  have hmin : 0.019 < relativeError (rungCoupling r) r := by
    by_cases hr : r = -106
    · rw [← hr] at hb
      exact hb.1
    · exact hb.1.trans (hm r hr)
  norm_num [relativeError] at hmin

end

end RecognitionPhysics.Derivation.Constants.ElectronRungExclusion
