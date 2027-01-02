import RecognitionPhysics.Derivation.Constants.GeometricCorrection
import RecognitionPhysics.Derivation.Constants.AlphaCorrectionWitnesses

/-!
# What a fixed first row leaves to fit

The two conventions use different subtractions. These tests decide
feasibility separately for each. They do not select a coefficient law
or assert either target as an observation.
-/

namespace RecognitionPhysics.Derivation.Constants.CorrectionEnvelope

open Filter AlphaConventions AlphaFormulaResiduals ExternalAnchors
open AlphaHigherOrder (delta_1 CODATA_alpha_inv n_fold_configs)
noncomputable section

/-- Fix the supplied coefficients through order one. -/
def CanFit (p : Rows) (e : ℕ → ℝ) (readout : (ℕ → ℝ) → ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ q : Rows, (∀ j ≤ 1, q j = p j) ∧
    (∀ k, ∀ i : Fin (n_fold_configs (2+k)), |q (2+k) i| ≤ e k) ∧
    Tendsto (readout (totals q)) atTop (nhds x)

variable {p : Rows} {e : ℕ → ℝ} {B c r x : ℝ}

theorem precision_bridge (h1 : totals p 1 = delta_1) :
    CanFit p e precision x ↔ Limited 1 p e delta_1 x := by
  have eq (q : Rows) (hp : ∀ j ≤ 1, q j = p j) : totals q 1 = delta_1 := by
    simpa only [totals, hp 1 le_rfl] using h1
  constructor
  · rintro ⟨q,hp,hq,hx⟩
    exact ⟨q,hp,hq,by simpa only [precision, eq q hp] using hx⟩
  · rintro ⟨q,hp,hq,hx⟩
    exact ⟨q,hp,hq,by simpa only [precision, eq q hp] using hx⟩

theorem first_values (h1 : totals p 1 = delta_1) :
    partialValue 1 p delta_1 = AlphaHigherOrder.alpha_seed ∧
    partialValue 1 p (AlphaHigherOrder.f_gap w8_from_eight_tick) = firstOrder := by
  simp only [partialValue, AlphaHigherOrder.partial_alpha, Finset.sum_range_one,
    zero_add, h1, firstOrder, sub_add_cancel, and_self]

/-- The completion in one equivalence need not be the completion in the other. -/
theorem reference_iff (h1 : totals p 1 = delta_1) (he : ∀ k, 0 ≤ e k)
    (hs : HasSum (capacity 1 e) B) :
    (CanFit p e precision CODATA_alpha_inv ↔
        AlphaHigherOrder.alpha_seed - CODATA_alpha_inv ≤ B) ∧
    (CanFit p e spectral CODATA_alpha_inv ↔ CODATA_alpha_inv - firstOrder ≤ B) := by
  have hl : CODATA_alpha_inv - AlphaHigherOrder.alpha_seed < 0 :=
    lt_trans required_tail_intervals.1.2 (by norm_num)
  have hu : 0 < CODATA_alpha_inv - firstOrder :=
    lt_trans (by norm_num) required_tail_intervals.2.1
  constructor
  · rw [precision_bridge h1, magnitude_iff he hs, (first_values h1).1,
      abs_of_neg hl, neg_sub]
  · change Limited 1 p e (AlphaHigherOrder.f_gap w8_from_eight_tick) _ ↔ _
    rw [magnitude_iff he hs, (first_values h1).2, abs_of_pos hu]

/-- The public interval uses the other reference numeral. Each condition
selects an attainable endpoint of that interval. -/
theorem reference_window_iff (h1 : totals p 1 = delta_1) (he : ∀ k, 0 ≤ e k)
    (hs : HasSum (capacity 1 e) B) :
    ((∃ x ∈ Set.Icc alpha_inv_bounds.lower alpha_inv_bounds.upper,
        CanFit p e precision x) ↔ AlphaHigherOrder.alpha_seed - alpha_inv_bounds.upper ≤ B) ∧
    ((∃ x ∈ Set.Icc alpha_inv_bounds.lower alpha_inv_bounds.upper,
        CanFit p e spectral x) ↔ alpha_inv_bounds.lower - firstOrder ≤ B) := by
  obtain ⟨ha,hb⟩ := reference_in_window
  have hB : 0 ≤ B :=
    hasSum_le (fun k => mul_nonneg (by positivity) (he k)) hasSum_zero hs
  constructor
  · simp only [precision_bridge h1]
    rw [window_iff he hs, (first_values h1).1]
    have h := required_tail_intervals.1.2
    constructor
    · rintro ⟨_,h₀,_⟩
      linarith only [h₀]
    · intro h₀
      exact ⟨(ha.trans hb).le, by linarith only [h₀], by linarith only [ha,h,hB]⟩
  · change (∃ x ∈ Set.Icc alpha_inv_bounds.lower alpha_inv_bounds.upper,
      Limited 1 p e (AlphaHigherOrder.f_gap w8_from_eight_tick) x) ↔ _
    rw [window_iff he hs, (first_values h1).2]
    have h := required_tail_intervals.2.1
    constructor
    · rintro ⟨_,_,h₀⟩
      linarith only [h₀]
    · intro h₀
      exact ⟨(ha.trans hb).le, by linarith only [hb,h,hB], by linarith only [h₀]⟩

theorem geometric_reference_iff (h1 : totals p 1 = delta_1)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hd : 102*r < 1) :
    (CanFit p (geometric c r) precision CODATA_alpha_inv ↔
      required 1 r (CODATA_alpha_inv - AlphaHigherOrder.alpha_seed) ≤ c) ∧
    (CanFit p (geometric c r) spectral CODATA_alpha_inv ↔
      required 1 r (CODATA_alpha_inv - firstOrder) ≤ c) := by
  constructor
  · rw [precision_bridge h1, geometric_iff hc hr hd, (first_values h1).1]
  · change Limited 1 p _ (AlphaHigherOrder.f_gap w8_from_eight_tick) _ ↔ _
    rw [geometric_iff hc hr hd, (first_values h1).2]

/-- The constants multiplying the geometric factor come only from the
public signed residual bounds and 102² entries in the first free row. -/
theorem required_intervals (hd : 102*r < 1) :
    required 1 r (CODATA_alpha_inv - AlphaHigherOrder.alpha_seed) ∈
      Set.Ioo (0.0001147710065312 * (1-102*r)) (0.0001147710065313 * (1-102*r)) ∧
    required 1 r (CODATA_alpha_inv - firstOrder) ∈
      Set.Ioo (0.0000007414104 * (1-102*r)) (0.0000007414106 * (1-102*r)) := by
  obtain ⟨⟨ha,hb⟩,⟨hu,hv⟩⟩ := required_tail_intervals
  have ht : 0 < 1-102*r := sub_pos.mpr hd
  have scale (a x b : ℝ) (h : 10404*a < |x|) (k : |x| < 10404*b) :
      required 1 r x ∈ Set.Ioo (a*(1-102*r)) (b*(1-102*r)) := by
    rw [required, Set.mem_Ioo]
    constructor <;> linarith only [mul_lt_mul_of_pos_right h ht, mul_lt_mul_of_pos_right k ht]
  constructor
  · apply scale <;> rw [abs_of_neg (lt_trans hb (by norm_num : (-1.1940775519508:ℝ) < 0))]
      <;> linarith only [ha,hb]
  · apply scale <;> rw [abs_of_pos (lt_trans (by norm_num : (0:ℝ) < 0.0077136348) hu)]
      <;> linarith only [hu,hv]

/-- Keeping both rows of the explicit precision witness already reaches
its target. The other subtraction then needs the full separation. -/
theorem two_term_criterion (he : ∀ k, 0 ≤ e k) (hs : HasSum (capacity 2 e) B) :
    Limited 2 (spread twoTerms) e delta_1 CODATA_alpha_inv ∧
    (Limited 2 (spread twoTerms) e (AlphaHigherOrder.f_gap w8_from_eight_tick)
      CODATA_alpha_inv ↔ separation ≤ B) := by
  have hp : partialValue 2 (spread twoTerms) delta_1 = CODATA_alpha_inv := by
    rw [partialValue, recover_stream, AlphaSeriesFreedom.next_step,
      twoTerms_second, ← twoTerms_first, AlphaSeriesFreedom.first_step]
    ring
  have hspectral : partialValue 2 (spread twoTerms) (AlphaHigherOrder.f_gap w8_from_eight_tick) =
      CODATA_alpha_inv - separation := by
    rw [partialValue, recover_stream]
    change spectral twoTerms 2 = _
    rw [spectral_subtraction, twoTerms_first]
    rw [partialValue, recover_stream] at hp
    unfold precision separation
    rw [twoTerms_first, hp]
  have hB : 0 ≤ B :=
    hasSum_le (fun k => mul_nonneg (by positivity) (he k)) hasSum_zero hs
  rw [magnitude_iff he hs, magnitude_iff he hs, hp, hspectral, sub_self, abs_zero,
    sub_sub_cancel, abs_of_pos separation_pos]
  exact ⟨hB,Iff.rfl⟩

end
end RecognitionPhysics.Derivation.Constants.CorrectionEnvelope
