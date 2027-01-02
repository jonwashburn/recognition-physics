import RecognitionPhysics.Derivation.Constants.AnchorCoordinates

/-! The best two-anchor fit as a function of a permitted tick displacement. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

def tickError (a : ExternalCalibration) : ℝ := |1 - tickRatio a|

def bestAnchorError (r : ℝ) : ℝ := max 0 (1 - balancedRatio * (1 + r))

theorem balanced_at_tick {t : ℝ} (ht : 0 < t) :
    ∃ a, actionRatio a = balancedRatio * t ∧ gravityRatio a = balancedRatio * t ∧
      tickRatio a = t :=
  (triple_iff _ _ t).mpr ⟨mul_pos balance_pos ht, mul_pos balance_pos ht, ht, (sq _).symm⟩

theorem anchor_le (a : ExternalCalibration) :
    1 - actionRatio a ≤ worstRelativeError a ∧ 1 - gravityRatio a ≤ worstRelativeError a :=
  ⟨(le_abs_self _).trans (le_max_left _ _), (le_abs_self _).trans (le_max_right _ _)⟩

theorem error_bound (a : ExternalCalibration) :
    1 - balancedRatio * tickRatio a ≤ worstRelativeError a := by
  obtain ⟨hx, hy⟩ := anchor_le a
  by_contra! h
  have ha : balancedRatio * tickRatio a < actionRatio a := by linarith
  have hg : balancedRatio * tickRatio a < gravityRatio a := by linarith
  have hp := mul_lt_mul ha hg.le (mul_pos balance_pos (tick_pos a)) (action_pos a).le
  rw [product, sq] at hp
  exact lt_irrefl _ hp

theorem error_equality (a : ExternalCalibration)
    (h : worstRelativeError a ≤ 1 - balancedRatio * tickRatio a) :
    actionRatio a = balancedRatio * tickRatio a ∧
    gravityRatio a = balancedRatio * tickRatio a := by
  have hx : balancedRatio * tickRatio a ≤ actionRatio a := by linarith [(anchor_le a).1]
  have hy : balancedRatio * tickRatio a ≤ gravityRatio a := by linarith [(anchor_le a).2]
  have hz := mul_pos balance_pos (tick_pos a)
  have he : actionRatio a = balancedRatio * tickRatio a := by
    apply le_antisymm _ hx
    by_contra! ha
    have hp := mul_lt_mul ha hy hz (action_pos a).le
    rw [product, sq] at hp
    exact lt_irrefl _ hp
  have hp := product a
  rw [he, sq] at hp
  exact ⟨he, mul_left_cancel₀ (ne_of_gt hz) hp⟩

theorem tick_upper {a : ExternalCalibration} {r : ℝ} (h : tickError a ≤ r) :
    tickRatio a ≤ 1 + r := by
  linarith [(abs_le.mp h).1]

theorem sharp_tick_allowance {r : ℝ} (hr : 0 ≤ r) :
    IsLeast {e : ℝ | ∃ a, tickError a ≤ r ∧ worstRelativeError a = e}
      (bestAnchorError r) := by
  constructor
  · by_cases h : balancedRatio * (1 + r) ≤ 1
    · obtain ⟨a, hx, hy, ht⟩ := balanced_at_tick (show 0 < 1 + r by linarith)
      refine ⟨a, ?_, ?_⟩
      · rw [tickError, ht, abs_le]
        constructor <;> linarith
      · rw [worstRelativeError, hx, hy, max_self, abs_of_nonneg (sub_nonneg.mpr h),
          bestAnchorError, max_eq_right (sub_nonneg.mpr h)]
    · have hp := balance_pos
      have hl : (1 : ℝ) ≤ 1 / balancedRatio := by
        rw [le_div_iff₀ hp, one_mul]
        exact balance_lt_one.le
      have hu : 1 / balancedRatio ≤ 1 + r := by
        rw [div_le_iff₀ hp, mul_comm]
        exact le_of_not_ge h
      obtain ⟨a, hx, hy, ht⟩ := balanced_at_tick (div_pos zero_lt_one hp)
      refine ⟨a, ?_, ?_⟩
      · rw [tickError, ht, abs_le]
        constructor <;> linarith
      · rw [worstRelativeError, hx, hy, mul_div_cancel₀ _ (ne_of_gt hp), max_self, sub_self,
          abs_zero, bestAnchorError, max_eq_left (by linarith)]
  · rintro e ⟨a, ht, rfl⟩
    exact max_le ((abs_nonneg _).trans (le_max_left _ _))
      ((sub_le_sub_left (mul_le_mul_of_nonneg_left (tick_upper ht) balance_pos.le) _).trans
        (error_bound a))


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
