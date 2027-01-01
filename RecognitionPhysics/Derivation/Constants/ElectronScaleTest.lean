import RecognitionPhysics.Derivation.Constants.NativeScaleCompatibility
import RecognitionPhysics.Derivation.Constants.ElectronRung
import RecognitionPhysics.Derivation.Constants.ExternalAnchors
import RecognitionPhysics.Derivation.Constants.PhiTightBracket

namespace RecognitionPhysics.Derivation.Constants.ElectronScaleTest

open Derivation NormalizationCalibration NativeScaleCompatibility ElectronRung

noncomputable section

def electronTick : ℝ :=
  phi ^ (2 : ℕ) * hbar_codata / (ExternalAnchors.electron_mass_kg * c_codata ^ 2)

def gravityTick : ℝ := Real.sqrt bitNorm * planck_time

def electronRatio (a : RSNativeUnits.ExternalCalibration) : ℝ :=
  RSNativeUnits.to_kg a electronAssignment / ExternalAnchors.electron_mass_kg

theorem assignment_identity : electronAssignment = hbar * phi ^ (2 : ℕ) := by
  rw [electronAssignment_spec.2]
  simp only [hbar, E_coh, tau0, tick, mul_one]
  rfl

theorem ratio_times_tick (a : RSNativeUnits.ExternalCalibration)
    (hh : hbar * action a = hbar_codata) :
    electronRatio a * a.seconds_per_tick = electronTick := by
  rw [action_eq] at hh
  rw [electronRatio, RSNativeUnits.to_kg, assignment_identity, electronTick, ← hh, c_codata]
  ring

theorem electron_fit_iff (a : RSNativeUnits.ExternalCalibration)
    (hh : hbar * action a = hbar_codata) :
    RSNativeUnits.to_kg a electronAssignment = ExternalAnchors.electron_mass_kg ↔
      a.seconds_per_tick = electronTick := by
  have hm : ExternalAnchors.electron_mass_kg ≠ 0 := by norm_num [ExternalAnchors.electron_mass_kg]
  rw [← div_eq_one_iff_eq hm, ← ratio_times_tick a hh]
  change electronRatio a = 1 ↔ _
  constructor
  · intro h
    rw [h, one_mul]
  · intro h
    exact mul_right_cancel₀ a.seconds_pos.ne.symm (h.symm.trans (one_mul _).symm)

theorem electron_tick_interval :
    3.372259e-21 < electronTick ∧ electronTick < 3.372261e-21 := by
  have hp : 0 < ExternalAnchors.electron_mass_kg * c_codata ^ 2 := by
    have := c_codata_pos
    unfold ExternalAnchors.electron_mass_kg
    positivity
  obtain ⟨hl, hu⟩ := PhiLadder.phi_bracket_tight
  rw [electronTick, lt_div_iff₀ hp, div_lt_iff₀ hp, phi_sq_eq]
  unfold hbar_codata c_codata ExternalAnchors.electron_mass_kg
  constructor <;> linarith

theorem gravity_tick_interval :
    8.977013e-44 < gravityTick ∧ gravityTick < 8.977016e-44 := by
  have hp : 0 < gravityTick := mul_pos (Real.sqrt_pos.mpr bitNorm_pos) planck_time_pos
  have hs : gravityTick ^ 2 = bitNorm * (hbar_codata * G_codata / c_codata ^ 5) := by
    rw [gravityTick, mul_pow, Real.sq_sqrt bitNorm_pos.le, planck_time,
      Real.sq_sqrt planck_time_inner_nonneg]
  obtain ⟨hl, hu⟩ := bitNorm_bounds
  unfold hbar_codata G_codata c_codata at hs
  constructor
  · rw [← sq_lt_sq₀ (by norm_num) hp.le]
    linarith
  · rw [← sq_lt_sq₀ hp.le (by norm_num)]
    linarith

theorem exact_calibration_mass_interval (a : RSNativeUnits.ExternalCalibration)
    (hh : hbar * action a = hbar_codata) (hg : G * gravitation a = G_codata) :
    3.7565e22 < electronRatio a ∧ electronRatio a < 3.7566e22 := by
  have ht : a.seconds_per_tick = gravityTick := exact_pair_forces_tick a hh hg
  obtain ⟨hl, hu⟩ := gravity_tick_interval
  obtain ⟨he, hf⟩ := electron_tick_interval
  constructor <;> rw [← mul_lt_mul_iff_left₀ a.seconds_pos, ratio_times_tick a hh, ht] <;>
    linarith

theorem no_simultaneous_fit (a : RSNativeUnits.ExternalCalibration) :
    ¬ (hbar * action a = hbar_codata ∧ G * gravitation a = G_codata ∧
      RSNativeUnits.to_kg a electronAssignment = ExternalAnchors.electron_mass_kg) := by
  rintro ⟨hh, hg, hm⟩
  have h := (exact_calibration_mass_interval a hh hg).1
  rw [electronRatio, hm, div_self (by norm_num [ExternalAnchors.electron_mass_kg])] at h
  norm_num at h

end

end RecognitionPhysics.Derivation.Constants.ElectronScaleTest
