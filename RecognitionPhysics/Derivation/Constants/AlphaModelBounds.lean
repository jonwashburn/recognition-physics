import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.GapWeightBounds
import RecognitionPhysics.Derivation.Constants.AlphaHigherOrder
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaCheckpointRateBandCoverageProbe

namespace RecognitionPhysics.Derivation.Constants

theorem gap_weight_approx :
    2.490 < w8_from_eight_tick ∧ w8_from_eight_tick < 2.491 := by
  obtain ⟨hl, hu⟩ := w8_matches_certified
  constructor <;> linarith

theorem log_phi_model_bounds :
    0.48121 < Real.log phi ∧ Real.log phi < 0.48122 := by
  obtain ⟨hlo, hhi⟩ := PhiLadder.phi_bracket_tight
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log phi_pos]
    have h := Real.exp_bound (show |(0.48121 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 10)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.2, hlo]
  · rw [← Real.exp_lt_exp, Real.exp_log phi_pos]
    have h := Real.exp_bound (show |(0.48122 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 10)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.1, hhi]

theorem gap_model_bounds :
    (1.198484494 : ℝ) < f_gap ∧ f_gap < 1.198513102 := by
  obtain ⟨hw, hw'⟩ := w8_matches_certified
  obtain ⟨hl, hl'⟩ := log_phi_model_bounds
  unfold f_gap
  constructor
  · have h := mul_lt_mul hw hl.le (by norm_num) w8_pos.le
    linarith
  · have h := mul_lt_mul hw' hl'.le (by linarith) (by norm_num)
    linarith

theorem alphaInv_model_bounds :
    137.0367 < alphaInv ∧ alphaInv < 137.0368 := by
  have hs : 138.230048 < alpha_seed := by
    unfold alpha_seed
    linarith [Real.pi_gt_d6]
  have hs' : alpha_seed < 138.230092 := by
    unfold alpha_seed
    linarith [Real.pi_lt_d6]
  have hs0 : 0 < alpha_seed := by linarith
  obtain ⟨hg, hg'⟩ := gap_model_bounds
  have hq : 0.0086702 < f_gap / alpha_seed := by
    rw [lt_div_iff₀ hs0]
    linarith
  have hq' : f_gap / alpha_seed < 0.0086705 := by
    rw [div_lt_iff₀ hs0]
    linarith
  have he : 0.99136697 < Real.exp (-(f_gap / alpha_seed)) := by
    apply lt_trans _ (Real.exp_lt_exp.mpr (neg_lt_neg hq'))
    have h := Real.exp_bound (show |(-0.0086705 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 6)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.1]
  have he' : Real.exp (-(f_gap / alpha_seed)) < 0.99136729 := by
    apply lt_trans (Real.exp_lt_exp.mpr (neg_lt_neg hq))
    have h := Real.exp_bound (show |(-0.0086702 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 6)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.2]
  unfold alphaInv
  constructor
  · have h := mul_lt_mul hs he.le (by norm_num) hs0.le
    linarith only [h]
  · have h := mul_lt_mul hs' he'.le (Real.exp_pos _) (by norm_num)
    linarith only [h]

theorem alphaInv_model_exceeds_supplied_references :
    AlphaHigherOrder.CODATA_alpha_inv + 0.0007 < alphaInv ∧
    (AlphaGenesis.AlphaCheckpointRateBandCoverageProbe.reportedMeasuredInverse : ℝ) +
      0.0007 < alphaInv := by
  have h := alphaInv_model_bounds.1
  unfold alphaInv alpha_seed at h
  norm_num [AlphaHigherOrder.CODATA_alpha_inv,
    AlphaGenesis.AlphaCheckpointRateBandCoverageProbe.reportedMeasuredInverse]
  constructor <;> linarith

end RecognitionPhysics.Derivation.Constants
