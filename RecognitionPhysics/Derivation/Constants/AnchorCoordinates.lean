import RecognitionPhysics.Derivation.Constants.NativeScaleCompatibility

/-! The action and gravity ratios determine the normalized tick exactly.
Conversely, any positive triple satisfying the product law has one realization. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open Derivation RSNativeUnits NormalizationCalibration NativeScaleCompatibility

def tickRatio (a : ExternalCalibration) : ℝ :=
  a.seconds_per_tick / Derivation.tau0

theorem tick_pos (a : ExternalCalibration) : 0 < tickRatio a :=
  div_pos a.seconds_pos Derivation.tau0_pos

theorem action_pos (a : ExternalCalibration) : 0 < actionRatio a :=
  div_pos (mul_pos hbar_pos (CalibrationInvariants.factor_pos _ _)) hbar_codata_pos

theorem gravity_pos (a : ExternalCalibration) : 0 < gravityRatio a :=
  div_pos (mul_pos G_pos (CalibrationInvariants.factor_pos _ _)) G_codata_pos

theorem balance_pos : 0 < balancedRatio := by linarith [balanced_interval.1]

theorem balance_lt_one : balancedRatio < 1 := by linarith [balanced_interval.2]

theorem product (a : ExternalCalibration) :
    actionRatio a * gravityRatio a = (balancedRatio * tickRatio a) ^ 2 := by
  have hb := bitNorm_pos
  rw [product_formula, tickRatio, mul_pow, balancedRatio, Real.sq_sqrt (by positivity)]
  ring

theorem tick_eq_iff (a : ExternalCalibration) {t : ℝ} (ht : 0 < t) :
    tickRatio a = t ↔ actionRatio a * gravityRatio a = (balancedRatio * t) ^ 2 := by
  rw [product, sq_eq_sq₀ (mul_pos balance_pos (tick_pos a)).le (mul_pos balance_pos ht).le,
    mul_right_inj' balance_pos.ne']

theorem pair_ext {a b : ExternalCalibration}
    (hx : actionRatio a = actionRatio b) (hy : gravityRatio a = gravityRatio b) : a = b :=
  (unique_pair (action_pos b) (gravity_pos b)).unique ⟨hx, hy⟩ ⟨rfl, rfl⟩

theorem triple_iff (x y t : ℝ) :
    (∃ a, actionRatio a = x ∧ gravityRatio a = y ∧ tickRatio a = t) ↔
    0 < x ∧ 0 < y ∧ 0 < t ∧ x * y = (balancedRatio * t) ^ 2 := by
  constructor
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact ⟨action_pos a, gravity_pos a, tick_pos a, product a⟩
  · rintro ⟨hx, hy, ht, he⟩
    obtain ⟨a, ⟨ha, hg⟩, _⟩ := unique_pair hx hy
    exact ⟨a, ha, hg, (tick_eq_iff a ht).mpr (by rw [ha, hg, he])⟩

theorem action_tick_unique {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ∃! a, actionRatio a = x ∧ tickRatio a = t := by
  let y := (balancedRatio * t) ^ 2 / x
  have hy : 0 < y := div_pos (pow_pos (mul_pos balance_pos ht) _) hx
  obtain ⟨a, ha, _, hs⟩ := (triple_iff x y t).mpr
    ⟨hx, hy, ht, mul_div_cancel₀ _ hx.ne'⟩
  refine ⟨a, ⟨ha, hs⟩, ?_⟩
  rintro b ⟨hb, hu⟩
  refine pair_ext (hb.trans ha.symm) ?_
  apply mul_left_cancel₀ hx.ne'
  calc
    x * gravityRatio b = (balancedRatio * t) ^ 2 := by rw [← hb, product, hu]
    _ = x * gravityRatio a := by rw [← ha, product, hs]

theorem gravity_tick_unique {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    ∃! a, gravityRatio a = y ∧ tickRatio a = t := by
  let x := (balancedRatio * t) ^ 2 / y
  have hx : 0 < x := div_pos (pow_pos (mul_pos balance_pos ht) _) hy
  obtain ⟨a, _, hg, hs⟩ := (triple_iff x y t).mpr
    ⟨hx, hy, ht, div_mul_cancel₀ _ hy.ne'⟩
  refine ⟨a, ⟨hg, hs⟩, ?_⟩
  rintro b ⟨hb, hu⟩
  refine pair_ext ?_ (hb.trans hg.symm)
  apply mul_right_cancel₀ hy.ne'
  calc
    actionRatio b * y = (balancedRatio * t) ^ 2 := by rw [← hb, product, hu]
    _ = actionRatio a * y := by rw [← hg, product, hs]

end RecognitionPhysics.Derivation.Constants.JointCalibration

end
