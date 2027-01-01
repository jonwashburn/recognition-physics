import RecognitionPhysics.Derivation.Constants.ElectronRungExclusion

namespace RecognitionPhysics.Derivation.Constants.ElectronUnitConventions

open Derivation NormalizationCalibration ElectronRung ExternalAnchors ElectronGravityInvariant
open ElectronRungExclusion

noncomputable section

theorem mass_raw_iff (m : ℝ) (r : ℤ) :
    RSNativeUnits.mass_raw m = massOnRung E_coh r ↔ m = phi ^ r := by
  rw [RSNativeUnits.mass_raw, RSNativeUnits.massQuantum, RSNativeUnits.cohQuantum,
    massOnRung, mul_comm E_coh]
  exact ⟨mul_right_cancel₀ E_coh_pos.ne.symm, fun hx => congrArg (fun x => x * E_coh) hx⟩

theorem assignment_in_quanta (m : ℝ) :
    RSNativeUnits.mass_raw m = electronAssignment ↔ m = phi ^ (2 : ℤ) :=
  mass_raw_iff m 2

theorem action_raw_iff (h : ℝ) :
    RSNativeUnits.action_raw h = hbar ↔ h = 1 := by
  rw [RSNativeUnits.action_raw, RSNativeUnits.hbarQuantum_eq_Ecoh,
    hbar_action_identity, mul_comm E_coh, tau0, tick]
  exact ⟨mul_right_cancel₀ E_coh_pos.ne.symm, fun hx => congrArg (fun x => x * E_coh) hx⟩

theorem coherent_units (g m h : ℝ) :
    coupling (g * E_coh) m h 1 =
      coupling g (RSNativeUnits.mass_raw m) (RSNativeUnits.action_raw h) 1 := by
  rw [coupling, coupling, RSNativeUnits.mass_raw, RSNativeUnits.massQuantum,
    RSNativeUnits.cohQuantum, RSNativeUnits.action_raw, RSNativeUnits.hbarQuantum_eq_Ecoh]
  have he := E_coh_pos
  by_cases hh : h = 0
  · simp [hh]
  field_simp

theorem counted_coupling (r : ℤ) :
    coupling (G * E_coh) (phi ^ r) 1 1 = rungCoupling r := by
  rw [coherent_units, (mass_raw_iff _ r).mpr rfl, (action_raw_iff _).mpr rfl]
  rfl

theorem no_counted_calibration (r : ℤ) (a : RSNativeUnits.ExternalCalibration)
    (hG : within3Sigma ((G * E_coh) * gravitation a) G_SI G_SI_uncertainty)
    (hl : hbar_SI ≤ action a) (hu : action a ≤ h_SI / (2 * Real.pi)) :
    RSNativeUnits.to_kg a (phi ^ r) ≠ electron_mass_kg := by
  intro hm
  have h := reference_interval hG hl hu
  rw [← hm, show c_SI = c_codata from rfl, ← one_mul (action a), calibration_cancels,
    counted_coupling] at h
  obtain ⟨hb, hu⟩ := best_rung h.1 h.2
  have hmin : 0.019 < relativeError (rungCoupling r) r := by
    by_cases hr : r = -106
    · rw [← hr] at hb
      exact hb.1
    · exact hb.1.trans (hu r hr)
  norm_num [relativeError] at hmin

end

end RecognitionPhysics.Derivation.Constants.ElectronUnitConventions
