import RecognitionPhysics.Derivation.Constants.NormalizationCalibration

namespace RecognitionPhysics.Derivation.Constants.NativeScaleCompatibility

open Derivation NormalizationCalibration

noncomputable section

def actionRatio (a : RSNativeUnits.ExternalCalibration) : ℝ :=
  hbar * action a / hbar_codata

def gravityRatio (a : RSNativeUnits.ExternalCalibration) : ℝ :=
  G * gravitation a / G_codata

theorem native_product : hbar * G = 1 / bitNorm := by
  rw [G_eq_bitNorm_form, lambda_rec, ell0, c]
  have hb := bitNorm_pos
  have hh := hbar_pos
  field_simp

theorem product_formula (a : RSNativeUnits.ExternalCalibration) :
    actionRatio a * gravityRatio a =
      (a.seconds_per_tick / Derivation.tau0) ^ 2 / (Real.pi * bitNorm) := by
  have hp := Real.pi_pos
  have hb := bitNorm_pos
  have hc := c_codata_pos
  have ht := Derivation.tau0_pos
  rw [actionRatio, gravityRatio, div_mul_div_comm, mul_mul_mul_comm,
    native_product, product_identity, ← canonical_product]
  field_simp

theorem unique_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃! a : RSNativeUnits.ExternalCalibration, actionRatio a = x ∧ gravityRatio a = y := by
  have hH := hbar_pos
  have hG := G_pos
  obtain ⟨a, ⟨ha, hg⟩, hu⟩ := unique_calibration
    (div_pos (mul_pos hx hbar_codata_pos) hH) (div_pos (mul_pos hy G_codata_pos) hG)
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · rw [actionRatio, ha, mul_div_cancel₀ _ hH.ne.symm, mul_div_cancel_right₀ _ hbar_codata_ne_zero]
  · rw [gravityRatio, hg, mul_div_cancel₀ _ hG.ne.symm, mul_div_cancel_right₀ _ G_codata_ne_zero]
  · rintro b ⟨hb, hc⟩
    rw [actionRatio, div_eq_iff hbar_codata_ne_zero] at hb
    rw [gravityRatio, div_eq_iff G_codata_ne_zero] at hc
    apply hu
    rw [eq_div_iff hH.ne.symm, eq_div_iff hG.ne.symm, mul_comm (action b), mul_comm (gravitation b)]
    exact ⟨hb, hc⟩

theorem exact_pair_exists :
    ∃! a : RSNativeUnits.ExternalCalibration,
      hbar * action a = hbar_codata ∧ G * gravitation a = G_codata := by
  simpa only [actionRatio, gravityRatio, div_eq_one_iff_eq hbar_codata_ne_zero,
    div_eq_one_iff_eq G_codata_ne_zero] using
    (unique_pair (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num))

theorem exact_pair_forces_tick (a : RSNativeUnits.ExternalCalibration)
    (hh : hbar * action a = hbar_codata) (hg : G * gravitation a = G_codata) :
    a.seconds_per_tick = Real.sqrt bitNorm * planck_time := by
  have hp := Real.pi_pos
  have hb := bitNorm_pos
  have ht := Derivation.tau0_pos
  have h := (product_formula a).symm
  rw [actionRatio, gravityRatio, hh, hg, div_self hbar_codata_ne_zero, div_self G_codata_ne_zero,
    one_mul, div_eq_one_iff_eq (by positivity), div_pow, div_eq_iff (by positivity)] at h
  apply (sq_eq_sq₀ a.seconds_pos.le (mul_nonneg (Real.sqrt_nonneg _) planck_time_pos.le)).mp
  rw [h, tau0_planck_relation, mul_pow, Real.sq_sqrt hb.le, div_pow, Real.sq_sqrt hp.le]
  field_simp

def balancedRatio := Real.sqrt (1 / (Real.pi * bitNorm))

theorem normalization_interval : 8.71034 < Real.pi * bitNorm ∧ Real.pi * bitNorm < 8.71035 := by
  obtain ⟨hl, hu⟩ := bitNorm_bounds
  constructor
  · linarith [mul_lt_mul Real.pi_gt_d20 hl.le (by norm_num) Real.pi_pos.le]
  · linarith [mul_lt_mul Real.pi_lt_d20 hu.le bitNorm_pos (by norm_num)]

theorem balanced_interval : 0.33883 < balancedRatio ∧ balancedRatio < 0.33884 := by
  have hp := mul_pos Real.pi_pos bitNorm_pos
  obtain ⟨hl, hu⟩ := normalization_interval
  unfold balancedRatio
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hp]
    linarith
  · rw [Real.sqrt_lt (by positivity) (by norm_num), div_lt_iff₀ hp]
    linarith

theorem fixed_tick_iff (a : RSNativeUnits.ExternalCalibration) :
    a.seconds_per_tick = Derivation.tau0 ↔ actionRatio a * gravityRatio a = balancedRatio ^ 2 := by
  have hb := bitNorm_pos
  rw [product_formula, balancedRatio, Real.sq_sqrt (by positivity)]
  constructor
  · intro h
    rw [h, div_self Derivation.tau0_ne_zero, one_pow]
  · intro h
    have hs : (a.seconds_per_tick / Derivation.tau0) ^ 2 = (1 : ℝ) ^ 2 := by
      rw [one_pow]
      rw [div_eq_div_iff (by positivity) (by positivity)] at h
      exact mul_right_cancel₀ (show Real.pi * bitNorm ≠ 0 by positivity) h
    have he := (sq_eq_sq₀ (div_pos a.seconds_pos Derivation.tau0_pos).le (by norm_num)).mp hs
    exact (div_eq_one_iff_eq Derivation.tau0_ne_zero).mp he

def worstRelativeError (a : RSNativeUnits.ExternalCalibration) : ℝ :=
  max |1 - actionRatio a| |1 - gravityRatio a|

theorem sharp_fixed_tick_error :
    IsLeast {e : ℝ | ∃ a : RSNativeUnits.ExternalCalibration,
      a.seconds_per_tick = Derivation.tau0 ∧ worstRelativeError a = e} (1 - balancedRatio) := by
  obtain ⟨hl, hu⟩ := balanced_interval
  have hp : 0 < balancedRatio := by linarith
  constructor
  · obtain ⟨a, ⟨ha, hg⟩, _⟩ := unique_pair hp hp
    refine ⟨a, (fixed_tick_iff a).mpr ?_, ?_⟩
    · rw [ha, hg, sq]
    · rw [worstRelativeError, ha, hg, max_self, abs_of_nonneg (by linarith)]
  · rintro e ⟨a, ht, rfl⟩
    by_contra! h
    rw [worstRelativeError, max_lt_iff] at h
    have ha : balancedRatio < actionRatio a := by linarith [le_abs_self (1 - actionRatio a)]
    have hg : balancedRatio < gravityRatio a := by linarith [le_abs_self (1 - gravityRatio a)]
    have hprod := mul_lt_mul ha hg.le hp (hp.trans ha).le
    rw [(fixed_tick_iff a).mp ht, sq] at hprod
    exact lt_irrefl _ hprod

theorem fixed_tick_error_exceeds (a : RSNativeUnits.ExternalCalibration)
    (ht : a.seconds_per_tick = Derivation.tau0) : 0.66116 < worstRelativeError a :=
  lt_of_lt_of_le (by linarith [balanced_interval.2] : 0.66116 < 1 - balancedRatio)
    (sharp_fixed_tick_error.2 ⟨a, ht, rfl⟩)

end

end RecognitionPhysics.Derivation.Constants.NativeScaleCompatibility
