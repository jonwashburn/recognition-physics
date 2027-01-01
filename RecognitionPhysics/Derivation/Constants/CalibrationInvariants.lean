import RecognitionPhysics.Derivation.Constants.CalibrationIdentification
import RecognitionPhysics.Derivation.Constants.Dimensions

namespace RecognitionPhysics.Derivation.Constants.CalibrationInvariants

open Dimensions RSNativeUnits CalibrationIdentification

noncomputable section

def scale (d : Dimension) (l t m : ℝ) : ℝ := l ^ d.L * t ^ d.T * m ^ d.M

theorem two_zpow_eq_one (n : ℤ) (h : (2 : ℝ) ^ n = 1) : n = 0 :=
  (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective (h.trans (zpow_zero _).symm)

theorem unrestricted_iff (d : Dimension) :
    (∀ l t m : ℝ, 0 < l → 0 < t → 0 < m → scale d l t m = 1) ↔ d = dim_one := by
  constructor
  · intro h
    have hl := h 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    have ht := h 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    have hm := h 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    simp only [scale, one_zpow, one_mul, mul_one] at hl ht hm
    cases d
    exact Dimension.mk.injEq _ _ _ _ _ _ |>.mpr
      ⟨two_zpow_eq_one _ hl, two_zpow_eq_one _ ht, two_zpow_eq_one _ hm⟩
  · rintro rfl l t m _ _ _
    simp [scale, dim_one]

def factor (d : Dimension) (a : ExternalCalibration) : ℝ :=
  scale d a.meters_per_voxel a.seconds_per_tick (a.joules_per_coh / 299792458 ^ 2)

theorem factor_pos (d : Dimension) (a : ExternalCalibration) : 0 < factor d a := by
  unfold factor scale
  have hl := a.meters_pos
  have ht := a.seconds_pos
  have he := a.joules_pos
  positivity

theorem converted_units (a : ExternalCalibration) (x : ℝ) :
    x * factor dim_L a = to_meters a x ∧
    x * factor dim_T a = to_seconds a x ∧
    x * factor dim_M a = to_kg a x ∧
    x * factor dim_c a = to_m_per_s a x ∧
    x * factor ⟨0, -1, 0⟩ a = to_hertz a x ∧
    x * factor ⟨2, -2, 1⟩ a = to_joules a x := by
  have hs := a.seconds_pos.ne.symm
  simp [factor, scale, dim_L, dim_T, dim_M, dim_c, meters_forced, div_eq_mul_inv]
  field_simp
  simp

theorem factor_split (d : Dimension) (a : ExternalCalibration) :
    factor d a = 299792458 ^ d.L * (1 / (299792458 : ℝ) ^ 2) ^ d.M *
      a.seconds_per_tick ^ (d.L + d.T) * a.joules_per_coh ^ d.M := by
  unfold factor scale
  rw [meters_forced a, mul_zpow, zpow_add₀ a.seconds_pos.ne.symm, div_zpow, div_zpow, one_zpow]
  ring

theorem fixed_speed_iff (d : Dimension) :
    (∀ a b : ExternalCalibration, factor d a = factor d b) ↔ d.L + d.T = 0 ∧ d.M = 0 := by
  constructor
  · intro h
    let a := calibrated 1 1 (by norm_num) (by norm_num)
    have hs := h (calibrated 2 1 (by norm_num) (by norm_num)) a
    have he := h (calibrated 1 2 (by norm_num) (by norm_num)) a
    have hk : (299792458 : ℝ) ^ d.L * (1 / (299792458 : ℝ) ^ 2) ^ d.M ≠ 0 := by
      positivity
    simp only [a, factor_split, calibrated, one_zpow, mul_one] at hs he
    exact ⟨two_zpow_eq_one _ (mul_left_cancel₀ hk (hs.trans (mul_one _).symm)),
      two_zpow_eq_one _ (mul_left_cancel₀ hk (he.trans (mul_one _).symm))⟩
  · rintro ⟨hs, he⟩ a b
    simp only [factor_split, hs, he, zpow_zero]

theorem ratio_as_factor (d e : Dimension) (a : ExternalCalibration) :
    factor d a / factor e a = factor ⟨d.L - e.L, d.T - e.T, d.M - e.M⟩ a := by
  have hm : a.joules_per_coh / (299792458 : ℝ) ^ 2 ≠ 0 := by
    have he := a.joules_pos
    positivity
  simp only [factor, scale, zpow_sub₀ a.meters_pos.ne.symm, zpow_sub₀ a.seconds_pos.ne.symm,
    zpow_sub₀ hm]
  ring

theorem ratio_invariant_iff (d e : Dimension) :
    (∀ a b : ExternalCalibration, factor d a / factor e a = factor d b / factor e b) ↔
      d.L + d.T = e.L + e.T ∧ d.M = e.M := by
  simp only [ratio_as_factor, fixed_speed_iff]
  omega

theorem speed_invariant_but_dimensionful :
    (∀ a b : ExternalCalibration, factor dim_c a = factor dim_c b) ∧ dim_c ≠ dim_one := by
  norm_num [fixed_speed_iff, dim_c, dim_one]

end

end RecognitionPhysics.Derivation.Constants.CalibrationInvariants
