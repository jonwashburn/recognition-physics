import RecognitionPhysics.Derivation.Constants.ElectronScaleTest

namespace RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant

open Derivation NormalizationCalibration NativeScaleCompatibility ElectronRung
open ElectronScaleTest ExternalAnchors

noncomputable section

def coupling (g m h v : ℝ) : ℝ := g * m ^ 2 / (h * v)

theorem calibration_cancels (a : RSNativeUnits.ExternalCalibration) (g m h : ℝ) :
    coupling (g * gravitation a) (RSNativeUnits.to_kg a m) (h * action a) c_codata =
      coupling g m h 1 := by
  have hs := a.seconds_pos
  have he := a.joules_pos
  rw [coupling, coupling, RSNativeUnits.to_kg, action_eq, gravitation_eq]
  change g * (c_codata ^ 5 * a.seconds_per_tick / a.joules_per_coh) *
      (m * a.joules_per_coh / c_codata ^ 2) ^ 2 /
      (h * (a.joules_per_coh * a.seconds_per_tick) * c_codata) = _
  have hc := c_codata_pos
  by_cases hh : h = 0
  · simp [hh]
  field_simp

theorem native_electron_coupling :
    coupling G electronAssignment hbar 1 = phi ^ 4 / bitNorm := by
  have hh := hbar_pos
  have hb := bitNorm_pos
  rw [coupling, assignment_identity, G_eq_bitNorm_form, lambda_rec, ell0, c]
  field_simp

theorem native_interval :
    2.47209 < coupling G electronAssignment hbar 1 ∧
    coupling G electronAssignment hbar 1 < 2.47210 := by
  have h4 : phi ^ 4 = 3 * phi + 2 := by
    calc
      phi ^ 4 = (phi ^ 2) ^ 2 := by ring
      _ = (phi + 1) ^ 2 := by rw [phi_sq_eq]
      _ = 3 * phi + 2 := by nlinarith [phi_sq_eq]
  obtain ⟨hl, hu⟩ := PhiLadder.phi_bracket_tight
  obtain ⟨hb, hc⟩ := bitNorm_bounds
  rw [native_electron_coupling, h4, lt_div_iff₀ bitNorm_pos, div_lt_iff₀ bitNorm_pos]
  constructor <;> linarith

theorem reduced_action_rounding :
    6.46e-44 < h_SI / (2 * Real.pi) - hbar_SI ∧
    h_SI / (2 * Real.pi) - hbar_SI < 6.47e-44 := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold h_SI hbar_SI
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem reference_interval {g h : ℝ} (hg : within3Sigma g G_SI G_SI_uncertainty)
    (hl : hbar_SI ≤ h) (hu : h ≤ h_SI / (2 * Real.pi)) :
    1.7516e-45 < coupling g electron_mass_kg h c_SI ∧
    coupling g electron_mass_kg h c_SI < 1.7520e-45 := by
  have hh := reduced_action_rounding.2
  have hp := mul_pos (hbar_SI_pos.trans_le hl) c_SI_pos
  rw [coupling, lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold within3Sigma withinSigma G_SI G_SI_uncertainty at hg
  rw [abs_le] at hg
  unfold electron_mass_kg c_SI
  unfold hbar_SI at hl hh
  constructor <;> linarith

theorem no_joint_calibration (a : RSNativeUnits.ExternalCalibration)
    (hG : within3Sigma (G * gravitation a) G_SI G_SI_uncertainty)
    (hl : hbar_SI ≤ hbar * action a) (hu : hbar * action a ≤ h_SI / (2 * Real.pi)) :
    RSNativeUnits.to_kg a electronAssignment ≠ electron_mass_kg := by
  intro hm
  have h := (reference_interval hG hl hu).2
  rw [← hm, show c_SI = c_codata from rfl, calibration_cancels] at h
  linarith [native_interval.1]

end

end RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant
