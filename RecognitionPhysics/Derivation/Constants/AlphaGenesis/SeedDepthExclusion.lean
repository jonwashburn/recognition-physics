import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammarVerdict
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedSeam

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthExclusion

open Constants.ExternalAnchors SeamGrammar SeamGrammarVerdict SeedSeam ResponseWeights

theorem discrete_weight_gap (n : ℕ) : latticeWeight n = 1 ∨ latticeWeight n ≤ 2/3 := by
  cases n with
  | zero => exact Or.inl latticeWeight_zero
  | succ n =>
    right
    have hρ : rho < 2/3 := by
      unfold rho
      rw [div_lt_iff₀ phi_pos]
      linarith [phi_gt_onePointFive]
    unfold latticeWeight
    rw [pow_succ]
    exact le_trans (mul_le_of_le_one_left rho_nonneg (pow_le_one₀ rho_nonneg rho_le_one)) hρ.le

theorem total_weight_gap (ds : List ℕ) :
    emittedWeightOf ds = ds.length ∨ emittedWeightOf ds ≤ (ds.length : ℝ) - 1/3 := by
  induction ds with
  | nil =>
    left
    simp [emittedWeightOf]
  | cons n ds ih =>
    have he : emittedWeightOf (n :: ds) = latticeWeight n + emittedWeightOf ds := by
      simp [emittedWeightOf]
    rw [he, List.length_cons, Nat.cast_succ]
    rcases discrete_weight_gap n with hn|hn <;> rcases ih with ih|ih
    · left
      linarith
    all_goals right; linarith

theorem emittedWeight_gap (d : Edge → ℕ) :
    emittedWeight d = 12 ∨ emittedWeight d ≤ 35/3 := by
  have h := total_weight_gap (edgeList.map d)
  rw [List.length_map, edgeList_length] at h
  rw [emittedWeight_eq_of d (edgeList.map d) rfl]
  norm_num at h
  exact h

theorem smaller_weight_overshoots {w : ℝ} (hw : w ≤ 35/3) :
    (0.0000043 : ℝ) < correctedAlphaInv (w * seamExcess) - alpha_inv_CODATA := by
  let t := Real.log phi * (delta2grammar - w * seamExcess)
  have hd : (0.0000003 : ℝ) < delta2grammar - w * seamExcess := by
    rw [delta2grammar_eq]
    linarith [mul_le_mul_of_nonneg_right hw seamExcess_pos.le, seamExcess_gt]
  have ht : (0.00000014 : ℝ) < t := by
    have hprod := mul_lt_mul_of_pos_left hd (Real.log_pos one_lt_phi)
    unfold t
    linarith [log_phi_gt]
  have hE : correctedAlphaInv (w * seamExcess) =
      correctedAlphaInv delta2grammar * Real.exp t := by
    rw [corrected_eq_exp, corrected_eq_exp, mul_assoc, ← Real.exp_add]
    congr 2
    unfold t
    ring
  have hp : (137 : ℝ) < correctedAlphaInv delta2grammar := by
    have hc : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
    linarith [miss_band.2]
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t)
    (show 0 ≤ correctedAlphaInv delta2grammar by linarith)
  have hlt := mul_lt_mul_of_pos_left ht (show 0 < correctedAlphaInv delta2grammar by linarith)
  rw [hE]
  linarith [miss_band.2]

theorem all_depths_miss (d : Edge → ℕ) :
    (0.0000043 : ℝ) <
      |correctedAlphaInv (seedSeamFunctional d spectralLoad) - alpha_inv_CODATA| := by
  rw [seedSeamFunctional_eq]
  change (0.0000043 : ℝ) < |correctedAlphaInv (emittedWeight d * seamExcess) - alpha_inv_CODATA|
  rcases emittedWeight_gap d with h|h
  · rw [h, ← delta2grammar_eq, abs_sub_comm]
    exact lt_of_lt_of_le miss_band.1 (le_abs_self _)
  · exact lt_of_lt_of_le (smaller_weight_overshoots h) (le_abs_self _)

theorem all_depths_outside_window (d : Edge → ℕ) :
    alpha_inv_CODATA_uncertainty <
      |correctedAlphaInv (seedSeamFunctional d spectralLoad) - alpha_inv_CODATA| :=
  lt_trans (show alpha_inv_CODATA_uncertainty < (0.0000043 : ℝ) by
    norm_num [alpha_inv_CODATA_uncertainty]) (all_depths_miss d)

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthExclusion
