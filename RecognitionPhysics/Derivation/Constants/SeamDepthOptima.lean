import RecognitionPhysics.Derivation.Constants.SeamWeightIntervals

namespace RecognitionPhysics.Derivation.Constants.SeamDepthOptima

open AlphaGenesis AlphaGenesis.SeamGrammar AlphaGenesis.SeedSeam
open AlphaGenesis.ResponseWeights AlphaGenesis.SeedDepthExclusion
open SeamWeightIntervals ExternalAnchors

noncomputable section

def error (w : ℝ) := |value w - alpha_inv_CODATA| / alpha_inv_CODATA_uncertainty

theorem width_pos : 0 < alpha_inv_CODATA_uncertainty := by
  norm_num [alpha_inv_CODATA_uncertainty]

theorem below_twelve {w : ℝ} (hw : w ≤ 35 / 3) : alpha_inv_CODATA < value w := by
  have h := (estimate (w := 35 / 3) (by norm_num) (by norm_num)).1
  exact lt_of_lt_of_le (lt_trans (by norm_num [below, alpha_inv_CODATA]) h)
    (value_decreasing.antitone hw)

theorem error_decreasing {x y : ℝ} (hxy : x < y) (hy : y ≤ 35 / 3) :
    error y < error x := by
  rw [error, error, abs_of_pos (sub_pos.mpr (below_twelve hy)),
    abs_of_pos (sub_pos.mpr (below_twelve (hxy.le.trans hy)))]
  exact (div_lt_div_iff_of_pos_right width_pos).mpr (sub_lt_sub_right (value_decreasing hxy) _)

theorem twelve_error : 219.11 < error 12 ∧ error 12 < 219.13 := by
  obtain ⟨hl, hu⟩ := twelve_interval
  have ht : value 12 < alpha_inv_CODATA := by unfold alpha_inv_CODATA; linarith
  rw [error, abs_of_neg (sub_neg.mpr ht), lt_div_iff₀ width_pos, div_lt_iff₀ width_pos]
  unfold alpha_inv_CODATA alpha_inv_CODATA_uncertainty
  constructor <;> linarith

theorem other_error {w : ℝ} (hw : w ≤ 35 / 3) : 801 < error w := by
  rw [error, abs_of_pos (sub_pos.mpr (below_twelve hw)), lt_div_iff₀ width_pos]
  have h := (estimate (w := 35 / 3) (by norm_num) (by norm_num)).1
  have h1 := h.trans_le (value_decreasing.antitone hw)
  have h2 : 137.036016 < below (35 / 3) := by norm_num [below]
  unfold alpha_inv_CODATA alpha_inv_CODATA_uncertainty
  linarith

theorem all_maps_minimum :
    IsLeast {x : ℝ | ∃ d : Edge → ℕ, error (emittedWeight d) = x} (error 12) := by
  constructor
  · refine ⟨fun _ => 0, ?_⟩
    rw [emittedWeight_eq_of _ [0,0,0,0,0,0,0,0,0,0,0,0] (by decide)]
    norm_num [emittedWeightOf, latticeWeight_zero]
  · rintro x ⟨d, rfl⟩
    rcases emittedWeight_gap d with h|h
    · exact le_of_eq (congrArg error h.symm)
    · linarith [twelve_error.2, other_error h]

def directDepth (e : Edge) : ℕ := if e = seedEdge then 0 else 1

theorem direct_spec : IsSeedDepth (fun _ _ => True) directDepth where
  seed_zero := if_pos rfl
  lipschitz := by
    intro e _ f _ _
    have h : directDepth f ≤ 1 := by unfold directDepth; split <;> decide
    omega
  descent := by
    intro e _ h
    refine ⟨seedEdge, by decide, trivial, ?_⟩
    simp [directDepth, h]

theorem direct_weight : emittedWeight directDepth = 1 + 11 / phi := by
  rw [emittedWeight_eq_of _ [1,1,0,1,1,1,1,1,1,1,1,1] (by decide)]
  norm_num [emittedWeightOf, latticeWeight_zero, latticeWeight_one]
  rw [show (11 : ℝ) / phi = 11 * (phi - 1) by rw [← inv_phi_eq]; ring]
  ring

theorem direct_weight_bound {step : Edge → Edge → Prop} {d : Edge → ℕ}
    (hd : IsSeedDepth step d) : emittedWeight d ≤ 1 + 11 / phi := by
  have hp (e : Edge) (he : e ∈ edgeList) : seedMeasure d e ≤ seedMeasure directDepth e := by
    by_cases h : e = seedEdge
    · simp only [h, seedMeasure, hd.seed_zero, direct_spec.seed_zero, le_refl]
    · obtain ⟨f, _, _, hf⟩ := hd.descent e he h
      rw [seedMeasure, seedMeasure, directDepth, if_neg h, ← hf]
      unfold latticeWeight
      rw [pow_succ, pow_one]
      exact mul_le_of_le_one_left rho_nonneg (pow_le_one₀ rho_nonneg rho_le_one)
  have hsum (ds : List Edge) (he : ∀ e ∈ ds, e ∈ edgeList) :
      (ds.map (seedMeasure d)).sum ≤ (ds.map (seedMeasure directDepth)).sum := by
    induction ds with
    | nil => simp
    | cons e ds ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact add_le_add (hp e (he e (by simp))) (ih (fun f hf => he f (by simp [hf])))
  rw [← direct_weight]
  exact hsum edgeList (fun _ he => he)

theorem direct_weight_interval :
    7.79837387 < 1 + 11 / phi ∧ 1 + 11 / phi < 7.79837388 := by
  rw [show (11 : ℝ) / phi = 11 * phi⁻¹ by ring]
  constructor <;> linarith [PhiLadder.phi_inv_bracket_tight.1, PhiLadder.phi_inv_bracket_tight.2]

theorem seed_minimum :
    IsLeast {x : ℝ | ∃ (step : Edge → Edge → Prop) (d : Edge → ℕ),
      IsSeedDepth step d ∧ error (emittedWeight d) = x} (error (1 + 11 / phi)) := by
  constructor
  · exact ⟨_, directDepth, direct_spec, congrArg error direct_weight⟩
  · rintro x ⟨step, d, hd, rfl⟩
    rcases (direct_weight_bound hd).eq_or_lt with h|h
    · exact le_of_eq (congrArg error h.symm)
    · exact (error_decreasing h (by linarith [direct_weight_interval.2])).le

theorem seed_error : 12643.01 < error (1 + 11 / phi) ∧ error (1 + 11 / phi) < 12643.04 := by
  obtain ⟨hl, hu⟩ := direct_weight_interval
  have h1 := (estimate (w := 7.79837388) (by norm_num) (by norm_num)).1.trans
    (value_decreasing hu)
  have h2 := (value_decreasing hl).trans (estimate (w := 7.79837387) (by norm_num) (by norm_num)).2
  have h3 : 137.0362646804 < below 7.79837388 := by norm_num [below]
  have h4 : above 7.79837387 < 137.0362646807 := by norm_num [above]
  rw [error, abs_of_pos (sub_pos.mpr (below_twelve (by linarith))), lt_div_iff₀ width_pos,
    div_lt_iff₀ width_pos]
  unfold alpha_inv_CODATA alpha_inv_CODATA_uncertainty
  constructor <;> linarith

end

end RecognitionPhysics.Derivation.Constants.SeamDepthOptima
