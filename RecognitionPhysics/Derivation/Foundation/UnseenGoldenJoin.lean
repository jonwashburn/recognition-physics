import RecognitionPhysics.Derivation.Foundation.GoldenVisibility

namespace RecognitionPhysics.Derivation.Foundation.UnseenGoldenJoin

noncomputable section

open GoldenThreshold GoldenVisibility
open RecognitionPhysics.Foundation GoldenScaling ObservableComparisons
open CountBrackets OrderedCost LiteralCalibration CalibrationBand CalibrationExtremes

/-- Change the report at two reciprocal irrational arguments, leaving all
    count readings untouched. -/
def altered (r x : ℝ) : ℝ :=
  if x = φ ∨ x⁻¹ = φ then r else NativeReporting.Jcost x

theorem unchanged_counts (r : ℝ) : NativeReporting.ReportsNativeLinear (altered r) 2 := by
  have hh : Irrational φ := Real.goldenRatio_irrational
  have hn (a b : ℕ) : (a : ℝ) / b ≠ φ := by
    intro h
    apply hh.ne_rational (a : ℤ) (b : ℤ)
    simpa only [Int.cast_natCast] using h.symm
  intro a b ha hb
  rw [altered, if_neg]
  · exact NativeReporting.jcost_reports a b ha hb
  · rw [inv_div]
    exact not_or.mpr ⟨hn a b, hn b a⟩

theorem symmetric (r x : ℝ) : altered r x⁻¹ = altered r x := by
  have h : NativeReporting.Jcost x⁻¹ = NativeReporting.Jcost x := by
    simp only [NativeReporting.Jcost, inv_inv, add_comm]
  simp only [altered, inv_inv, h, or_comm]

theorem altered_nonneg {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) : 0 ≤ altered r x := by
  rw [altered]
  split
  · exact hr
  · exact cost_nonneg hx

theorem chosen_reading (r : ℝ) : altered r φ = r := by simp [altered]

theorem bracketed_iff (r : ℝ) : Bracketed (altered r) ↔ r = φ - 3 / 2 := by
  rw [← exact_iff_bracketed (by norm_num : (0 : ℝ) < 2) (unchanged_counts r)]
  constructor
  · intro h
    simpa only [chosen_reading, golden_cost, div_self (show (2 : ℝ) ≠ 0 by norm_num),
      one_mul] using h φ (zero_lt_one.trans phi_gt_one)
  · rintro rfl x _
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul, altered]
    split
    · next h =>
        rcases h with rfl | h
        · exact golden_cost.symm
        · have hi := congrArg NativeReporting.Jcost h
          have he : NativeReporting.Jcost x⁻¹ = NativeReporting.Jcost x := by
            simp only [NativeReporting.Jcost, inv_inv, add_comm]
          rw [he, golden_cost] at hi
          exact hi.symm
    · rfl

def hierarchy : ClosedObservableFramework where
  S := ℕ
  T := Nat.succ
  r := fun k => φ ^ k
  r_pos := fun _ => pow_pos (zero_lt_one.trans phi_gt_one) _
  nontrivial := ⟨0, 1, by simpa using phi_gt_one.ne⟩
  S_countable := ⟨id, Function.surjective_id⟩
  no_continuous_moduli := fun f hf => (not_countable (α := ℝ)) ⟨⟨f, hf⟩⟩
  charge := fun _ => 1
  charge_conserved := fun _ => rfl

theorem hierarchy_golden (k : hierarchy.S) : hierarchy.r (hierarchy.T k) = φ * hierarchy.r k := by
  change ℕ at k
  change φ ^ (k + 1) = φ * φ ^ k
  rw [pow_succ, mul_comm]

theorem report_at_golden (r : ℝ) :
    ReportedJoin (altered r) (orbitLevels hierarchy (0 : ℕ)) ↔ 0 < r := by
  have hb : altered r 1 = 0 := balanced_report (by norm_num : (0 : ℝ) < 2) (unchanged_counts r)
  have h := above_iff hb.le (orbitLevels_pos hierarchy (0 : ℕ))
  simp only [Above, sub_zero] at h
  rw [h]
  change (φ ^ 2 = φ ^ 1 + φ ^ 0 ∧ 0 < altered r (φ ^ 1 / φ ^ 0)) ↔ _
  simp [phi_equation, chosen_reading]

/-- Nonnegativity, reciprocity and exact count reports can coexist with a
    missing golden join, even with unrestricted comparisons. -/
theorem missed_join :
    (∀ e, ReferenceComparisons hierarchy e) ∧
    InitialCostlyJoin (orbitLevels hierarchy (0 : ℕ)) ∧
    ¬ ReportedJoin (altered 0) (orbitLevels hierarchy (0 : ℕ)) := by
  refine ⟨fun e => (comparisons_iff_similarity _ e).2 ⟨φ, hierarchy_golden⟩, ?_, ?_⟩
  · refine ⟨0, 1, by decide, by decide, ?_, ?_⟩
    · change φ ^ 2 = φ ^ 0 + φ ^ 1
      simp [phi_equation, add_comm]
    · apply (cost_pos_iff (div_pos (orbitLevels_pos _ _ _) (orbitLevels_pos _ _ _))).2
      change φ ^ 1 / φ ^ 0 ≠ 1
      simpa using phi_gt_one.ne.symm
  · rw [report_at_golden]
    simp

end

end RecognitionPhysics.Derivation.Foundation.UnseenGoldenJoin
