import RecognitionPhysics.Derivation.Constants.MovingTickError

/-! The unique minimum of the largest relative error when the two anchors and
the tick all receive the same tolerance. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

def jointError (a : ExternalCalibration) : ℝ := max (tickError a) (worstRelativeError a)

def jointFloor : ℝ := (1 - balancedRatio) / (1 + balancedRatio)

theorem joint_identity : 1 - jointFloor = balancedRatio * (1 + jointFloor) := by
  have hp : 0 < 1 + balancedRatio := by linarith [balance_pos]
  unfold jointFloor
  field_simp
  ring

theorem joint_interval : 0.49383 < jointFloor ∧ jointFloor < 0.49385 := by
  have hp : 0 < 1 + balancedRatio := by linarith [balance_pos]
  obtain ⟨hl, hu⟩ := balanced_interval
  rw [jointFloor, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem joint_bound (a : ExternalCalibration) : jointFloor ≤ jointError a := by
  have ht : tickError a ≤ jointError a := le_max_left _ _
  have he : worstRelativeError a ≤ jointError a := le_max_right _ _
  have hp : 0 < 1 + balancedRatio := by linarith [balance_pos]
  rw [jointFloor, div_le_iff₀ hp]
  linarith [error_bound a, mul_le_mul_of_nonneg_left (tick_upper ht) balance_pos.le]

theorem joint_equality (a : ExternalCalibration) :
    jointError a = jointFloor ↔
      actionRatio a = 1 - jointFloor ∧ gravityRatio a = 1 - jointFloor ∧
      tickRatio a = 1 + jointFloor := by
  constructor
  · intro h
    obtain ⟨ht, he⟩ := max_le_iff.mp (show max (tickError a) (worstRelativeError a) ≤ jointFloor
      from h.le)
    have hu := tick_upper ht
    have hs : tickRatio a = 1 + jointFloor := by
      apply le_antisymm hu
      by_contra! hc
      linarith [mul_lt_mul_of_pos_left hc balance_pos, joint_identity, error_bound a]
    obtain ⟨hx, hy⟩ := error_equality a (by rw [hs, ← joint_identity]; linarith)
    rw [hs, ← joint_identity] at hx hy
    exact ⟨hx, hy, hs⟩
  · rintro ⟨hx, hy, ht⟩
    have hn : 0 ≤ jointFloor := by linarith [joint_interval.1]
    rw [jointError, tickError, worstRelativeError, hx, hy, ht,
      show 1 - (1 + jointFloor) = -jointFloor by ring, abs_neg, sub_sub_cancel,
      abs_of_nonneg hn, max_self, max_self]

theorem unique_minimum : ∃! a, jointError a = jointFloor := by
  obtain ⟨a, hx, hy, ht⟩ := balanced_at_tick
    (show 0 < 1 + jointFloor by linarith [joint_interval.1])
  rw [← joint_identity] at hx hy
  refine ⟨a, (joint_equality a).mpr ⟨hx, hy, ht⟩, ?_⟩
  intro b hb
  obtain ⟨h, k, _⟩ := (joint_equality b).mp hb
  exact pair_ext (h.trans hx.symm) (k.trans hy.symm)

/-- The same bound works even when the proposed tolerance is outside [0, 1]. -/
theorem tolerance_iff (r : ℝ) :
    (∃ a, |1 - actionRatio a| ≤ r ∧ |1 - gravityRatio a| ≤ r ∧ |1 - tickRatio a| ≤ r) ↔
    jointFloor ≤ r := by
  constructor
  · rintro ⟨a, hx, hy, ht⟩
    exact (joint_bound a).trans (max_le ht (max_le hx hy))
  · intro h
    obtain ⟨a, ha, _⟩ := unique_minimum
    have he : jointError a ≤ r := ha.le.trans h
    rw [jointError, worstRelativeError, max_le_iff, max_le_iff] at he
    exact ⟨a, he.2.1, he.2.2, he.1⟩


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
