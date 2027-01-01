import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.PhiTightBracket

namespace RecognitionPhysics.Derivation.Constants.AlphaInputIntervals

open PhiLadder

theorem weight_interval :
    2.4905692754536 < w8_from_eight_tick ∧ w8_from_eight_tick < 2.4905692754537 := by
  obtain ⟨hp, hq⟩ := phi_bracket_tight
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg 2
  have hr : 1.4142135623730950 < Real.sqrt 2 := by nlinarith
  have hs : Real.sqrt 2 < 1.4142135623730951 := by nlinarith
  have ha : 0 < 204 + 130 * Real.sqrt 2 := by positivity
  unfold w8_from_eight_tick
  exact ⟨by linarith [mul_lt_mul_of_pos_left hq ha],
    by linarith [mul_lt_mul_of_pos_left hp ha]⟩

theorem log_phi_interval :
    0.48121182505960 < Real.log phi ∧ Real.log phi < 0.48121182505961 := by
  obtain ⟨hp, hq⟩ := phi_bracket_tight
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log phi_pos]
    have h := Real.exp_bound (show |(0.48121182505960 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 16)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.2, hp]
  · rw [← Real.exp_lt_exp, Real.exp_log phi_pos]
    have h := Real.exp_bound (show |(0.48121182505961 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 16)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.1, hq]

theorem gap_interval : 1.1984913864783 < f_gap ∧ f_gap < 1.1984913864786 := by
  obtain ⟨hw, hv⟩ := weight_interval
  obtain ⟨hl, hu⟩ := log_phi_interval
  unfold f_gap
  constructor
  · linarith [mul_lt_mul hw hl.le (by norm_num) w8_pos.le]
  · linarith [mul_lt_mul hv hu.le (by linarith) (by norm_num)]

theorem seed_interval : 138.2300767579508 < alpha_seed ∧ alpha_seed < 138.2300767579510 := by
  unfold alpha_seed
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem curvature_interval : 0.0032998005415 < -delta_kappa ∧ -delta_kappa < 0.0032998005416 := by
  have hp : 0 < 102 * Real.pi ^ 5 := by positivity
  have hl : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hu : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  unfold delta_kappa
  rw [← neg_div, neg_neg, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · linarith [pow_le_pow_left₀ Real.pi_pos.le hu.le 5]
  · linarith [pow_le_pow_left₀ (by norm_num) hl.le 5]

theorem exp_factor_interval :
    0.9913672134251 < Real.exp (-(f_gap / alpha_seed)) ∧
    Real.exp (-(f_gap / alpha_seed)) < 0.9913672134253 := by
  obtain ⟨hs, ht⟩ := seed_interval
  obtain ⟨hg, hh⟩ := gap_interval
  have hp : 0 < alpha_seed := by linarith
  have hl : 0.00867026492777 < f_gap / alpha_seed := by
    rw [lt_div_iff₀ hp]
    linarith
  have hu : f_gap / alpha_seed < 0.00867026492779 := by
    rw [div_lt_iff₀ hp]
    linarith
  constructor
  · apply lt_trans _ (Real.exp_lt_exp.mpr (neg_lt_neg hu))
    have h := Real.exp_bound (show |(-0.00867026492779 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 8)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.1]
  · apply lt_trans (Real.exp_lt_exp.mpr (neg_lt_neg hl))
    have h := Real.exp_bound (show |(-0.00867026492777 : ℝ)| ≤ 1 by norm_num)
      (by norm_num : (0 : ℕ) < 8)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h.2]

theorem exponential_interval : 137.0367660070 < alphaInv ∧ alphaInv < 137.0367660072 := by
  obtain ⟨hs, ht⟩ := seed_interval
  obtain ⟨hl, hu⟩ := exp_factor_interval
  unfold alphaInv
  constructor
  · linarith [mul_lt_mul hs hl.le (by norm_num) (by linarith)]
  · linarith [mul_lt_mul ht hu.le (Real.exp_pos _) (by norm_num)]

end RecognitionPhysics.Derivation.Constants.AlphaInputIntervals
