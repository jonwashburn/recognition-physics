import RecognitionPhysics.Derivation.Constants.PlanckReadouts
import RecognitionPhysics.Derivation.Constants.MovingTickError
import RecognitionPhysics.Derivation.Constants.PhiTightBracket

/-!
# The two simultaneous fits and the least common error

All five inputs here refer to the direct conversions in PlanckReadouts.
The error is relative to the supplied references. No individual error
allowance or empirical accuracy is assumed.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.PlanckConflict

open PlanckUnitAudit PlanckReadouts RSNativeUnits NativeScaleCompatibility JointCalibration

theorem root_bounds : 0.30028 < root ∧ root < 0.30029 := by
  have hf : phi ^ 5 = 5 * phi + 3 := by
    linear_combination (phi ^ 3 + phi ^ 2 + 2 * phi + 3) * phi_sq_eq
  have hi : hbar = 1 / (5 * phi + 3) := by
    rw [hbar_eq_phi_inv_fifth, Real.rpow_neg phi_pos.le, one_div, ← hf]
    norm_cast
  have hp : 0 < 5 * phi + 3 := by linarith [phi_pos]
  rw [root, Real.lt_sqrt (by norm_num), Real.sqrt_lt hbar_pos.le (by norm_num), hi,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  obtain ⟨hl,hu⟩ := PhiLadder.phi_bracket_tight
  constructor <;> linarith

theorem factor_bounds : 3.330 < 1 / root ∧ 1 / root < 3.331 := by
  rw [lt_div_iff₀ root_pos, div_lt_iff₀ root_pos]
  obtain ⟨hl,hu⟩ := root_bounds
  constructor <;> linarith

theorem exact_anchors (a : ExternalCalibration) :
    (actionRatio a = 1 ∧ gravityRatio a = 1) ↔
      lengthRatio a = 1 / root ∧ timeRatio a = 1 / root ∧ massRatio a = 1 := by
  rw [equal_anchors, same_ratio, eq_div_iff root_pos.ne.symm, mul_comm (timeRatio a)]
  tauto

theorem exact_triple (a : ExternalCalibration) :
    (lengthRatio a = 1 ∧ timeRatio a = 1 ∧ massRatio a = 1) ↔
    actionRatio a = root ∧ gravityRatio a = root := by
  have hr : root * timeRatio a = root ↔ timeRatio a = 1 := by
    constructor
    · intro h
      exact mul_left_cancel₀ root_pos.ne.symm (h.trans (mul_one root).symm)
    · intro h
      rw [h, mul_one]
  rw [equal_anchors, same_ratio, hr]
  tauto

theorem triple_exists :
    ∃! a, lengthRatio a = 1 ∧ timeRatio a = 1 ∧ massRatio a = 1 := by
  simp_rw [exact_triple]
  exact unique_pair root_pos root_pos

theorem anchors_exist :
    ∃! a, actionRatio a = 1 ∧ gravityRatio a = 1 ∧
      lengthRatio a = 1 / root ∧ timeRatio a = 1 / root ∧ massRatio a = 1 := by
  obtain ⟨a, ⟨hx,hy⟩, hu⟩ := unique_pair one_pos one_pos
  exact ⟨a, ⟨hx,hy,(exact_anchors a).mp ⟨hx,hy⟩⟩, fun b hb => hu b ⟨hb.1,hb.2.1⟩⟩

theorem incompatible (a : ExternalCalibration) (hx : actionRatio a = 1)
    (hy : gravityRatio a = 1) : 1 < lengthRatio a ∧ 1 < timeRatio a := by
  obtain ⟨hl,ht,_⟩ := (exact_anchors a).mp ⟨hx,hy⟩
  rw [hl,ht]
  constructor <;> exact lt_trans (by norm_num) factor_bounds.1

def discrepancy (a : ExternalCalibration) :=
  max (worstRelativeError a)
    (max |1 - lengthRatio a| (max |1 - timeRatio a| |1 - massRatio a|))

def leastError := (1 - root) / (1 + root)

theorem least_bounds : 0.5381 < leastError ∧ leastError < 0.5382 := by
  have hp := add_pos one_pos root_pos
  rw [leastError, lt_div_iff₀ hp, div_lt_iff₀ hp]
  obtain ⟨hl,hu⟩ := root_bounds
  constructor <;> linarith

theorem at_balance : 1 - leastError = root * (1 + leastError) := by
  have hp := add_pos one_pos root_pos
  unfold leastError
  field_simp
  ring

theorem clock (a : ExternalCalibration) :
    balancedRatio * tickRatio a = root * timeRatio a := by
  apply (sq_eq_sq₀ (mul_pos balance_pos (tick_pos a)).le
    (mul_pos root_pos (time_pos a)).le).mp
  rw [← JointCalibration.product, ← PlanckReadouts.product]

theorem time_limit (a : ExternalCalibration) :
    timeRatio a ≤ 1 + discrepancy a := by
  have ht : |1 - timeRatio a| ≤ discrepancy a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith [(abs_le.mp ht).1]

theorem bound (a : ExternalCalibration) : leastError ≤ discrepancy a := by
  have he := (error_bound a).trans
    (show worstRelativeError a ≤ discrepancy a from le_max_left _ _)
  rw [clock] at he
  rw [leastError, div_le_iff₀ (add_pos one_pos root_pos)]
  linarith [mul_le_mul_of_nonneg_left (time_limit a) root_pos.le]

theorem equality (a : ExternalCalibration) :
    discrepancy a = leastError ↔
    actionRatio a = 1 - leastError ∧ gravityRatio a = 1 - leastError := by
  constructor
  · intro h
    have ha : worstRelativeError a ≤ leastError := h ▸ (show worstRelativeError a ≤
      discrepancy a from le_max_left _ _)
    have ht := time_limit a
    rw [h] at ht
    have he : balancedRatio * tickRatio a ≤ 1 - leastError := by
      rw [clock, at_balance]
      exact mul_le_mul_of_nonneg_left ht root_pos.le
    have heq : balancedRatio * tickRatio a = 1 - leastError :=
      le_antisymm he (by linarith [error_bound a])
    rw [← heq]
    exact error_equality a (by rw [heq]; linarith)
  · rintro ⟨hx,hy⟩
    obtain ⟨ht,hm⟩ := (equal_anchors _ _).mp ⟨hx,hy⟩
    rw [at_balance] at ht
    have ht1 := mul_left_cancel₀ root_pos.ne.symm ht
    have hn : 0 ≤ leastError := by linarith [least_bounds.1]
    rw [discrepancy, same_ratio, worstRelativeError, hx, hy, ht1, hm, sub_self,
      abs_zero, sub_sub_cancel, show 1 - (1 + leastError) = -leastError by ring,
      abs_neg, abs_of_nonneg hn, max_eq_left hn, max_self, max_self]

theorem unique_optimum : ∃! a, discrepancy a = leastError := by
  have hp : 0 < 1 - leastError := by linarith [least_bounds.2]
  simp_rw [equality]
  exact unique_pair hp hp

theorem tolerance_iff (r : ℝ) :
    (∃ a, discrepancy a ≤ r) ↔ leastError ≤ r := by
  obtain ⟨a,ha,_⟩ := unique_optimum
  exact ⟨fun ⟨b,hb⟩ => (bound b).trans hb, fun h => ⟨a,ha.le.trans h⟩⟩

end RecognitionPhysics.Derivation.Constants.PlanckConflict

end
