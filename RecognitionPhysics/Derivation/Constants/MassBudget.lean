import RecognitionPhysics.Derivation.Constants.MassAnchorCost

namespace RecognitionPhysics.Derivation.Constants.MassBudget

noncomputable section

open MassShape MassCalibrationRatios MassCalibrationIdentity MassAnchorCost NativeScaleCompatibility
open RSNativeUnits

/-- Anchor tolerance needed to reach the balanced mass scale at the reference rung. -/
def threshold := deviation balance

/-- Smallest feasible origin at anchor tolerance d, for 0 ≤ d ≤ threshold. -/
def edge (d : ℝ) := Real.sqrt (couplingRatio * (1 - d) / (1 + d))

theorem threshold_bounds : 0.08824 < threshold ∧ threshold < 0.08831 := by
  have hp : 0 < couplingRatio + balance ^ 2 := by linarith [ratio_pos, sq_nonneg balance]
  have hl : (0.92403343 : ℝ) ^ 2 ≤ balance ^ 2 := by
    exact pow_le_pow_left₀ (by norm_num) numeric.1.1.le 2
  have hu : balance ^ 2 ≤ (0.92403345 : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith [numeric.1.1]) numeric.1.2.le 2
  rw [threshold, deviation, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [ratio_bounds.1, ratio_bounds.2]

theorem threshold_pos : 0 < threshold := by linarith [threshold_bounds.1]

theorem equation_edge {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) :
    edge d ^ 2 * (1 + d) = couplingRatio * (1 - d) := by
  have hi : 0 < 1 - d := by linarith [threshold_bounds.2]
  have hp : 0 < 1 + d := by linarith
  rw [edge, Real.sq_sqrt (div_pos (mul_pos ratio_pos hi) hp).le,
    div_mul_cancel₀ _ hp.ne.symm]

theorem edge_bounds {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) :
    balance ≤ edge d ∧ edge d < 1.010 := by
  have he := equation_edge hd hu
  have hb : balance ^ 2 * (1 + threshold) = couplingRatio * (1 - threshold) :=
    equation balance
  have hl : balance ^ 2 ≤ edge d ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1 + d by linarith)).mp
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg balance),
      mul_le_mul_of_nonneg_left hu ratio_pos.le]
  have hx : 0 ≤ edge d := Real.sqrt_nonneg _
  have ht : edge d ^ 2 ≤ couplingRatio := by
    linarith [mul_nonneg (sq_nonneg (edge d)) hd, mul_nonneg ratio_pos.le hd]
  exact ⟨by nlinarith, by nlinarith [ratio_bounds.2]⟩

theorem edge_pos {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) : 0 < edge d := by
  linarith [numeric.1.1, (edge_bounds hd hu).1]

theorem edge_threshold : edge threshold = balance := by
  have h := equation_edge threshold_pos.le le_rfl
  have hb : balance ^ 2 * (1 + threshold) = couplingRatio * (1 - threshold) :=
    equation balance
  have he := mul_right_cancel₀ (show 1 + threshold ≠ 0 by linarith [threshold_pos])
    (h.trans hb.symm)
  nlinarith [edge_pos threshold_pos.le le_rfl, numeric.1.1]

theorem feasible_bounds {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold)
    {a : ExternalCalibration} (ha : Budget a d) :
    edge d ≤ origin a ∧ edge d * origin a ≤ couplingRatio := by
  obtain ⟨hl, hh⟩ := band_iff.mp ha.1
  obtain ⟨gl, gh⟩ := band_iff.mp ha.2
  have he := equation_edge hd hu
  have hs : edge d ^ 2 ≤ origin a ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1 + d by linarith)).mp
    linarith [mul_le_mul_of_nonneg_left hl ratio_pos.le, identity a,
      mul_le_mul_of_nonneg_left gh (sq_nonneg (origin a))]
  have ht : origin a ^ 2 * (1 - d) ≤ couplingRatio * (1 + d) := by
    linarith [mul_le_mul_of_nonneg_left hh ratio_pos.le, identity a,
      mul_le_mul_of_nonneg_left gl (sq_nonneg (origin a))]
  have hsq : (edge d * origin a) ^ 2 ≤ couplingRatio ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1 - d by linarith [threshold_bounds.2])).mp
    calc
      _ = edge d ^ 2 * (origin a ^ 2 * (1 - d)) := by ring
      _ ≤ edge d ^ 2 * (couplingRatio * (1 + d)) :=
        mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = couplingRatio * (edge d ^ 2 * (1 + d)) := by ring
      _ = _ := by rw [he]; ring
  exact ⟨by nlinarith [origin_pos a], by nlinarith [ratio_pos]⟩

end

end RecognitionPhysics.Derivation.Constants.MassBudget
