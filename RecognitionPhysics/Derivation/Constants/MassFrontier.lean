import RecognitionPhysics.Derivation.Constants.MassBudgetWinner

namespace RecognitionPhysics.Derivation.Constants.MassFrontier

noncomputable section

open MassShape MassCalibrationRatios MassCalibrationIdentity MassBudget MassBudgetProton
open MassBudgetWinner NativeScaleCompatibility RSNativeUnits

/-- The upper limits on the two anchor errors and the three mass errors are independent. -/
def Achievable (d t : ℝ) : Prop :=
  ∃ (a : ExternalCalibration) (e p m : ℤ), Budget a d ∧ CalibratedFit a e p m t

def optimum (d : ℝ) : ℝ := edgeError (min d threshold)

theorem saturated {d : ℝ} (hd : threshold ≤ d) : optimum d = floorError := by
  rw [optimum, min_eq_right hd, edgeError, edge_threshold, balanced.1]
  ring

theorem lower {d t : ℝ} (h : Achievable d t) : 0 ≤ d ∧ optimum d ≤ t := by
  obtain ⟨a, e, p, m, ha, hf⟩ := h
  have hd : 0 ≤ d := (abs_nonneg _).trans ha.1
  refine ⟨hd, ?_⟩
  rcases le_total d threshold with hu | hu
  · rw [optimum, min_eq_left hu]
    by_contra! ht
    exact ht.ne (edge_unique hd hu ha hf ht.le).1
  · rw [saturated hu]
    exact free_lower hf

theorem witness {d t : ℝ} (hd : 0 ≤ d) (ht : optimum d ≤ t) :
    ∃ a : ExternalCalibration, actionRatio a = 1 - min d threshold ∧
      gravityRatio a = 1 + min d threshold ∧ Budget a d ∧
      CalibratedFit a (-106) (-90) (-95) t := by
  have hl := le_min hd threshold_pos.le
  have hu := min_le_right d threshold
  obtain ⟨a, ha, _⟩ := unique_pair
    (show 0 < 1 - min d threshold by linarith [threshold_bounds.2])
    (show 0 < 1 + min d threshold by linarith)
  obtain ⟨hb, hf⟩ := edge_attained hl hu ha ht
  have h := min_le_left d threshold
  exact ⟨a, ha.1, ha.2, ⟨le_trans hb.1 h, le_trans hb.2 h⟩, hf⟩

theorem achievable_iff (d t : ℝ) : Achievable d t ↔ 0 ≤ d ∧ optimum d ≤ t := by
  refine ⟨lower, ?_⟩
  rintro ⟨hd, ht⟩
  obtain ⟨a, _, _, ha, hf⟩ := witness hd ht
  exact ⟨a, -106, -90, -95, ha, hf⟩

theorem strict_tradeoff {d b : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hb : b ≤ threshold) :
    optimum b < optimum d := by
  have hu := hdb.le.trans hb
  have hl := hd.trans hdb.le
  have he := equation_edge hd hu
  have hf := equation_edge hl hb
  have hs : edge b ^ 2 < edge d ^ 2 := by
    apply (mul_lt_mul_iff_of_pos_right (show 0 < 1 + d by linarith)).mp
    linarith [mul_le_mul_of_nonneg_left hdb.le (sq_nonneg (edge b)),
      mul_lt_mul_of_pos_left hdb ratio_pos]
  have hlt : edge b < edge d := by nlinarith [edge_pos hd hu]
  rw [optimum, optimum, min_eq_left hb, min_eq_left hu, edgeError, edgeError]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_right hlt (by linarith [order.2.2])) _

theorem floor_iff (d : ℝ) : Achievable d floorError ↔ threshold ≤ d := by
  rw [achievable_iff]
  constructor
  · rintro ⟨hd, ht⟩
    by_contra! hb
    have h := strict_tradeoff hd hb le_rfl
    rw [saturated le_rfl] at h
    exact h.not_ge ht
  · intro h
    exact ⟨threshold_pos.le.trans h, (saturated h).le⟩

theorem common_iff (t : ℝ) : Achievable t t ↔ floorError ≤ t := by
  constructor
  · rintro ⟨a, e, p, m, _, hf⟩
    exact free_lower hf
  · intro ht
    have h : threshold ≤ t := by linarith [threshold_bounds.2, numeric.2.1]
    rw [achievable_iff, saturated h]
    exact ⟨threshold_pos.le.trans h, ht⟩

end

end RecognitionPhysics.Derivation.Constants.MassFrontier
