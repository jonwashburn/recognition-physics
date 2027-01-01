import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthExclusion
import RecognitionPhysics.Derivation.Constants.AlphaInputIntervals

namespace RecognitionPhysics.Derivation.Constants.SeamWeightIntervals

open AlphaGenesis AlphaGenesis.SeamGrammar AlphaGenesis.SeamGrammarVerdict
open AlphaInputIntervals ExternalAnchors

noncomputable section

def value (w : ℝ) := correctedAlphaInv (w * seamExcess)

def exponentPerEdge := Real.log phi * seamExcess

theorem load_interval :
    0.01801756415005 < spectralLoad ∧ spectralLoad < 0.01801756415007 := by
  have hs : 0 < alpha_seed := by linarith [seed_interval.1]
  rw [spectralLoad, channelBudget_eq_alpha_seed, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor <;> linarith [seed_interval.1, seed_interval.2, weight_interval.1, weight_interval.2]

theorem excess_interval :
    0.0000009748639922 < seamExcess ∧ seamExcess < 0.0000009748639939 := by
  obtain ⟨hx, hy⟩ := load_interval
  have h1 := pow_le_pow_left₀ (by norm_num) hx.le 3
  have h2 := pow_le_pow_left₀ spectralLoad_pos.le hy.le 3
  have h3 := delta3grammar_gt
  have h4 := delta3grammar_lt
  rw [delta3grammar, delta2grammar_eq] at h3 h4
  constructor <;> linarith

theorem exponent_interval :
    0.0000004691160808 < exponentPerEdge ∧ exponentPerEdge < 0.0000004691160817 := by
  obtain ⟨hl, hu⟩ := log_phi_interval
  obtain ⟨he, hf⟩ := excess_interval
  rw [exponentPerEdge]
  constructor
  · linarith [mul_lt_mul hl he.le (by norm_num) (by linarith)]
  · linarith [mul_lt_mul hu hf.le seamExcess_pos (by norm_num)]

theorem value_eq (w : ℝ) : value w = alphaInv * Real.exp (-(w * exponentPerEdge)) := by
  rw [value, ← alphaInvGenesis_eq_alphaInv, ← corrected_at_zero, corrected_eq_exp,
    corrected_eq_exp, mul_assoc, ← Real.exp_add, exponentPerEdge]
  congr 2
  ring

theorem value_decreasing : StrictAnti value := by
  intro a b h
  exact corrected_strictAnti (mul_lt_mul_of_pos_right h seamExcess_pos)

theorem expansion_bounds {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 * (2 / 9) ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 + x ^ 3 * (2 / 9) := by
  have ha : |(-x)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hx]; exact hy
  have hb := Real.exp_bound ha (n := 3) (by norm_num)
  rw [abs_le, abs_neg, abs_of_nonneg hx] at hb
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  constructor <;> linarith

def below (w : ℝ) :=
  let x := w * 0.0000004691160817
  137.0367660070 * (1 - x + x ^ 2 / 2 - x ^ 3 * (2 / 9))

def above (w : ℝ) :=
  let x := w * 0.0000004691160808
  137.0367660072 * (1 - x + x ^ 2 / 2 + x ^ 3 * (2 / 9))

theorem estimate {w : ℝ} (hx : 0 ≤ w) (hy : w ≤ 12) :
    below w < value w ∧ value w < above w := by
  have h1 := expansion_bounds (x := w * 0.0000004691160817) (by positivity) (by linarith)
  have h2 := expansion_bounds (x := w * 0.0000004691160808) (by positivity) (by linarith)
  have hp := mul_le_mul_of_nonneg_left exponent_interval.2.le hx
  have hq := mul_le_mul_of_nonneg_left exponent_interval.1.le hx
  rw [value_eq]
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (h1.1.trans (Real.exp_le_exp.mpr (neg_le_neg hp))) (by norm_num))
      (mul_lt_mul_of_pos_right exponential_interval.1 (Real.exp_pos _))
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right exponential_interval.2 (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (neg_le_neg hq)).trans h2.2) (by norm_num))

theorem twelve_interval :
    137.0359945753 < value 12 ∧ value 12 < 137.0359945756 := by
  obtain ⟨hl, hu⟩ := estimate (w := 12) (by norm_num) le_rfl
  exact ⟨lt_trans (by norm_num [below]) hl, hu.trans (by norm_num [above])⟩

theorem required_weight {w : ℝ}
    (h : within3Sigma (value w) alpha_inv_CODATA alpha_inv_CODATA_uncertainty) :
    11.9274 < w ∧ w < 11.9295 := by
  unfold within3Sigma withinSigma alpha_inv_CODATA alpha_inv_CODATA_uncertainty at h
  rw [abs_le] at h
  constructor
  · by_contra! hle
    have h1 := value_decreasing.antitone hle
    have h2 := (estimate (w := 11.9274) (by norm_num) (by norm_num)).1
    have h3 : 137.035999240 < below 11.9274 := by norm_num [below]
    linarith
  · by_contra! hge
    have h1 := value_decreasing.antitone hge
    have h2 := (estimate (w := 11.9295) (by norm_num) (by norm_num)).2
    have h3 : above 11.9295 < 137.035999114 := by norm_num [above]
    linarith

theorem fitted_weight :
    11.9274 < closingLoad / seamExcess ∧ closingLoad / seamExcess < 11.9295 := by
  apply required_weight
  rw [value, div_mul_cancel₀ _ seamExcess_pos.ne.symm, corrected_at_closingLoad]
  norm_num [within3Sigma, withinSigma, alpha_inv_CODATA_uncertainty]

end

end RecognitionPhysics.Derivation.Constants.SeamWeightIntervals
