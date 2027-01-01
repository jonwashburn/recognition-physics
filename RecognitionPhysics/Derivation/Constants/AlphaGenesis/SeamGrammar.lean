import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.AlphaDerivation
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.LoopCertificate

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace SeamGrammar

noncomputable section

theorem sqrt2_gt : (1.414213562 : ℝ) < Real.sqrt 2 := by
  have hx : (0 : ℝ) ≤ (1.414213562 : ℝ) := by norm_num
  have hsq : (1.414213562 : ℝ) ^ 2 < (2 : ℝ) := by norm_num
  exact (Real.lt_sqrt hx).2 hsq

theorem sqrt2_lt : Real.sqrt 2 < (1.414213563 : ℝ) := by
  have hx : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
  have hy : (0 : ℝ) ≤ (1.414213563 : ℝ) := by norm_num
  have hsq : (2 : ℝ) < (1.414213563 : ℝ) ^ 2 := by norm_num
  exact (Real.sqrt_lt hx hy).2 hsq

theorem sqrt5_gt : (2.236067977 : ℝ) < Real.sqrt 5 := by
  have hx : (0 : ℝ) ≤ (2.236067977 : ℝ) := by norm_num
  have hsq : (2.236067977 : ℝ) ^ 2 < (5 : ℝ) := by norm_num
  exact (Real.lt_sqrt hx).2 hsq

theorem sqrt5_lt : Real.sqrt 5 < (2.236067978 : ℝ) := by
  have hx : (0 : ℝ) ≤ (5 : ℝ) := by norm_num
  have hy : (0 : ℝ) ≤ (2.236067978 : ℝ) := by norm_num
  have hsq : (5 : ℝ) < (2.236067978 : ℝ) ^ 2 := by norm_num
  exact (Real.sqrt_lt hx hy).2 hsq

theorem phi_gt : (1.6180339885 : ℝ) < Constants.phi := by
  have h5 := sqrt5_gt
  unfold Constants.phi
  linarith

theorem phi_lt : Constants.phi < (1.618033989 : ℝ) := by
  have h5 := sqrt5_lt
  unfold Constants.phi
  linarith

theorem w8_seven_eq :
    7 * Constants.w8_from_eight_tick =
      246 + 145 * Real.sqrt 2 - 102 * Real.sqrt 5 -
        65 * (Real.sqrt 2 * Real.sqrt 5) := by
  unfold Constants.w8_from_eight_tick Constants.phi
  ring

theorem w8_gt : (2.49056923 : ℝ) < Constants.w8_from_eight_tick := by
  have h7 := w8_seven_eq
  have h2l := sqrt2_gt
  have h5h := sqrt5_lt
  have hprod : Real.sqrt 2 * Real.sqrt 5 < 1.414213563 * 2.236067978 :=
    mul_lt_mul'' sqrt2_lt sqrt5_lt (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 5)
  nlinarith [h7, h2l, h5h, hprod]

theorem w8_lt : Constants.w8_from_eight_tick < (2.49056932 : ℝ) := by
  have h7 := w8_seven_eq
  have h2h := sqrt2_lt
  have h5l := sqrt5_gt
  have hprod : (1.414213562 : ℝ) * 2.236067977 < Real.sqrt 2 * Real.sqrt 5 :=
    mul_lt_mul'' sqrt2_gt sqrt5_gt (by norm_num) (by norm_num)
  nlinarith [h7, h2h, h5l, hprod]

theorem channelBudget_gt : (138.2300767579 : ℝ) < channelBudget := by
  rw [channelBudget_eq]
  have hpi := Real.pi_gt_d20
  nlinarith [hpi]

theorem channelBudget_lt : channelBudget < (138.2300767580 : ℝ) := by
  rw [channelBudget_eq]
  have hpi := Real.pi_lt_d20
  nlinarith [hpi]

theorem spectralLoad_gt : (0.0180175638 : ℝ) < spectralLoad := by
  unfold spectralLoad
  rw [lt_div_iff₀ channelBudget_pos]
  have h1 : (0.0180175638 : ℝ) * channelBudget <
      0.0180175638 * 138.2300767580 :=
    mul_lt_mul_of_pos_left channelBudget_lt (by norm_num)
  have h2 : (0.0180175638 : ℝ) * 138.2300767580 < 2.49056923 := by norm_num
  linarith [w8_gt]

theorem spectralLoad_lt : spectralLoad < (0.0180175646 : ℝ) := by
  unfold spectralLoad
  rw [div_lt_iff₀ channelBudget_pos]
  have h1 : (0.0180175646 : ℝ) * 138.2300767579 <
      0.0180175646 * channelBudget :=
    mul_lt_mul_of_pos_left channelBudget_gt (by norm_num)
  have h2 : (2.49056932 : ℝ) < 0.0180175646 * 138.2300767579 := by norm_num
  linarith [w8_lt]

theorem spectralLoad_le_one : spectralLoad ≤ 1 :=
  le_of_lt (lt_trans spectralLoad_lt (by norm_num))

theorem spectralLoad_lt_fiftieth : spectralLoad < 1 / 50 :=
  lt_trans spectralLoad_lt (by norm_num)

theorem sinh_sub_self_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 3 / 6 + t ^ 5 / 120 ≤ Real.sinh t - t ∧
      Real.sinh t - t ≤ t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 2520 := by
  have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have habsneg : |(-t)| ≤ 1 := by rwa [abs_neg]
  have h1 := Real.exp_bound habs (n := 8) (by norm_num)
  have h2 := Real.exp_bound habsneg (n := 8) (by norm_num)
  have hSp : (∑ m ∈ Finset.range 8, t ^ m / (m.factorial : ℝ)) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
        t ^ 7 / 5040 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hSm : (∑ m ∈ Finset.range 8, (-t) ^ m / (m.factorial : ℝ)) =
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720 -
        t ^ 7 / 5040 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [hSp] at h1
  rw [hSm, abs_neg, abs_of_nonneg ht0] at h2
  rw [abs_of_nonneg ht0] at h1
  have hcoef : (((8 : ℕ).succ : ℝ) / (((8 : ℕ).factorial : ℝ) * (8 : ℕ))) =
      9 / 322560 := by
    norm_num [Nat.factorial]
  rw [hcoef] at h1 h2
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hsinh : Real.sinh t = (Real.exp t - Real.exp (-t)) / 2 := Real.sinh_eq t
  have ht87 : t ^ 8 ≤ t ^ 7 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have ht8nn : (0 : ℝ) ≤ t ^ 8 := pow_nonneg ht0 8
  constructor
  · rw [hsinh]; linarith [h1'.1, h2'.2]
  · rw [hsinh]; linarith [h1'.2, h2'.1]

def seamExcess : ℝ := Real.sinh spectralLoad - spectralLoad

def seamCount : ℕ := AlphaDerivation.cube_edges AlphaDerivation.D

theorem seamCount_eq : seamCount = 12 := rfl

def seamFunctional (t : ℝ) : ℝ := (seamCount : ℝ) * (Real.sinh t - t)

def delta2grammar : ℝ := seamFunctional spectralLoad

theorem delta2grammar_eq : delta2grammar = 12 * seamExcess := by
  unfold delta2grammar seamFunctional seamExcess
  rw [seamCount_eq]
  norm_num

def delta3grammar : ℝ := delta2grammar - 2 * spectralLoad ^ 3

theorem seamExcess_bounds :
    spectralLoad ^ 3 / 6 + spectralLoad ^ 5 / 120 ≤ seamExcess ∧
      seamExcess ≤ spectralLoad ^ 3 / 6 + spectralLoad ^ 5 / 120 +
        spectralLoad ^ 7 / 2520 :=
  sinh_sub_self_bounds spectralLoad_pos.le spectralLoad_le_one

theorem seamExcess_pos : 0 < seamExcess := by
  have h := seamExcess_bounds.1
  have h3 : 0 < spectralLoad ^ 3 := pow_pos spectralLoad_pos 3
  have h5 : 0 < spectralLoad ^ 5 := pow_pos spectralLoad_pos 5
  linarith

theorem seamExcess_gt : (0.00000097484 : ℝ) < seamExcess := by
  have hlow := seamExcess_bounds.1
  have h3 : (0.0180175638 : ℝ) ^ 3 < spectralLoad ^ 3 :=
    pow_lt_pow_left₀ spectralLoad_gt (by norm_num) (by norm_num)
  have h5 : (0 : ℝ) ≤ spectralLoad ^ 5 := pow_nonneg spectralLoad_pos.le 5
  nlinarith [hlow, h3, h5]

theorem seamExcess_lt : seamExcess < (0.00000097487 : ℝ) := by
  have hhi := seamExcess_bounds.2
  have h3 : spectralLoad ^ 3 < (0.0180175646 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  have h5 : spectralLoad ^ 5 < (0.0180175646 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  have h7 : spectralLoad ^ 7 < (0.0180175646 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  nlinarith [hhi, h3, h5, h7]

theorem delta2grammar_scale_lower : 2 * spectralLoad ^ 3 ≤ delta2grammar := by
  have hlow := seamExcess_bounds.1
  have h5 : (0 : ℝ) ≤ spectralLoad ^ 5 := pow_nonneg spectralLoad_pos.le 5
  rw [delta2grammar_eq]
  linarith

theorem delta2grammar_scale_upper :
    delta2grammar ≤ (201 / 100) * spectralLoad ^ 3 := by
  have hhi := seamExcess_bounds.2
  have hx0 : 0 < spectralLoad := spectralLoad_pos
  have hx : spectralLoad < 1 / 50 := spectralLoad_lt_fiftieth
  have h2 : spectralLoad ^ 2 < 1 / 2500 := by nlinarith
  have h4 : spectralLoad ^ 4 < 1 / 6250000 := by nlinarith [pow_pos hx0 2]
  have h3pos : 0 < spectralLoad ^ 3 := pow_pos hx0 3
  have e5 : spectralLoad ^ 5 = spectralLoad ^ 3 * spectralLoad ^ 2 := by ring
  have e7 : spectralLoad ^ 7 = spectralLoad ^ 3 * spectralLoad ^ 4 := by ring
  rw [delta2grammar_eq]
  nlinarith [hhi, h2, h4, h3pos,
    mul_lt_mul_of_pos_left h2 h3pos, mul_lt_mul_of_pos_left h4 h3pos]

theorem delta2grammar_gt : (0.0000116981 : ℝ) < delta2grammar := by
  have hscale := delta2grammar_scale_lower
  have h3 : (0.0180175638 : ℝ) ^ 3 < spectralLoad ^ 3 :=
    pow_lt_pow_left₀ spectralLoad_gt (by norm_num) (by norm_num)
  nlinarith [hscale, h3]

theorem delta2grammar_lt : delta2grammar < (0.0000116985 : ℝ) := by
  have hhi := seamExcess_bounds.2
  have h3 : spectralLoad ^ 3 < (0.0180175646 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  have h5 : spectralLoad ^ 5 < (0.0180175646 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  have h7 : spectralLoad ^ 7 < (0.0180175646 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  rw [delta2grammar_eq]
  nlinarith [hhi, h3, h5, h7]

theorem delta3grammar_scale_lower :
    spectralLoad ^ 5 / 10 ≤ delta3grammar := by
  have hlow := seamExcess_bounds.1
  unfold delta3grammar
  rw [delta2grammar_eq]
  linarith

theorem delta3grammar_scale_upper :
    delta3grammar ≤ (11 / 100) * spectralLoad ^ 5 := by
  have hhi := seamExcess_bounds.2
  have h75 : spectralLoad ^ 7 ≤ spectralLoad ^ 5 :=
    pow_le_pow_of_le_one spectralLoad_pos.le spectralLoad_le_one (by norm_num)
  have h5nn : (0 : ℝ) ≤ spectralLoad ^ 5 := pow_nonneg spectralLoad_pos.le 5
  unfold delta3grammar
  rw [delta2grammar_eq]
  linarith

theorem delta3grammar_pos : 0 < delta3grammar := by
  have h := delta3grammar_scale_lower
  have h5 : 0 < spectralLoad ^ 5 := pow_pos spectralLoad_pos 5
  linarith

theorem delta3grammar_gt : (0.00000000018987 : ℝ) < delta3grammar := by
  have hscale := delta3grammar_scale_lower
  have h5 : (0.0180175638 : ℝ) ^ 5 < spectralLoad ^ 5 :=
    pow_lt_pow_left₀ spectralLoad_gt (by norm_num) (by norm_num)
  nlinarith [hscale, h5]

theorem delta3grammar_lt : delta3grammar < (0.00000000018989 : ℝ) := by
  have hhi := seamExcess_bounds.2
  have h5 : spectralLoad ^ 5 < (0.0180175646 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  have h7 : spectralLoad ^ 7 < (0.0180175646 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ spectralLoad_lt spectralLoad_pos.le (by norm_num)
  unfold delta3grammar
  rw [delta2grammar_eq]
  nlinarith [hhi, h5, h7]

structure SeamGrammarAdmissibility where
  seam_count_is_voxel_edges :
    seamCount = AlphaDerivation.cube_edges AlphaDerivation.D
  seam_count_value : seamCount = 12
  evaluated_at_forced_load :
    delta2grammar = (seamCount : ℝ) * (Real.sinh spectralLoad - spectralLoad)
  excess_odd : ∀ t : ℝ, Real.sinh (-t) - (-t) = -(Real.sinh t - t)
  excess_zero_at_zero : Real.sinh 0 - 0 = 0
  linear_part_absorbed : HasDerivAt (fun t : ℝ => Real.sinh t - t) 0 0
  quadratic_term_absent : HasDerivAt (fun t : ℝ => Real.cosh t - 1) 0 0
  third_order_onset : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    t ^ 3 / 6 ≤ Real.sinh t - t ∧
      Real.sinh t - t ≤ t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 2520
  o2_from_same_functional :
    delta3grammar = delta2grammar - 2 * spectralLoad ^ 3
  scale_window :
    2 * spectralLoad ^ 3 ≤ delta2grammar ∧
      delta2grammar ≤ (201 / 100) * spectralLoad ^ 3

def seamGrammarAdmissibility : SeamGrammarAdmissibility where
  seam_count_is_voxel_edges := rfl
  seam_count_value := seamCount_eq
  evaluated_at_forced_load := rfl
  excess_odd := by
    intro t
    rw [Real.sinh_neg]
    ring
  excess_zero_at_zero := by rw [Real.sinh_zero]; ring
  linear_part_absorbed := by
    have h := (Real.hasDerivAt_sinh 0).sub (hasDerivAt_id 0)
    simpa [Real.cosh_zero] using h
  quadratic_term_absent := by
    have h := (Real.hasDerivAt_cosh 0).sub_const 1
    simpa [Real.sinh_zero] using h
  third_order_onset := by
    intro t ht0 ht1
    have h := sinh_sub_self_bounds ht0 ht1
    have h5 : (0 : ℝ) ≤ t ^ 5 := pow_nonneg ht0 5
    have h7 : (0 : ℝ) ≤ t ^ 7 := pow_nonneg ht0 7
    exact ⟨by linarith [h.1], h.2⟩
  o2_from_same_functional := rfl
  scale_window := ⟨delta2grammar_scale_lower, delta2grammar_scale_upper⟩

end

end SeamGrammar
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
