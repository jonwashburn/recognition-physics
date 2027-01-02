import RecognitionPhysics.Physics.Gravity.ExponentialCurvature

namespace RecognitionPhysics.Physics.Gravity.CosmologicalExample

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open ExponentialMetric ExponentialCurvature EinsteinFactor TraceFreeStationarity TraceFreeTests

theorem proportional (q : ℝ) (hq : q ≠ 0) :
    Proportional (metric q hq) (fun _ => 3 / q) := by
  intro x i j
  rw [ricci_formula, entries, base]
  split_ifs <;> field_simp
  simp

/-- Both signs are represented with no signature convention fixed.
    A negative q reverses the sign of every metric entry. -/
theorem all_factors (c : ℝ) :
    ∃ g : SmoothMetric, ∀ x i j, ricci g x i j = c * g.val x i j := by
  by_cases hc : c = 0
  · exact ⟨minkowskiMetric, by simp [hc, minkowski_ricci_zero]⟩
  have hn := div_ne_zero (show (3 : ℝ) ≠ 0 by norm_num) hc
  refine ⟨metric (3 / c) hn, ?_⟩
  intro x i j
  rw [proportional _ hn x i j, show (3 : ℝ) / (3 / c) = c by field_simp]

theorem strict_example (q : ℝ) (hq : q ≠ 0) :
    Stationary (metric q hq) ∧ ¬ IsStationaryEH (metric q hq) := by
  constructor
  · exact (stationary_iff _).mpr (EinsteinFactor.unique _ (proportional q hq))
  · intro h
    have he := (stationary_iff_ricci_zero _).mp h 0 0 0
    rw [ricci_formula] at he
    norm_num [base, weight] at he

end

end RecognitionPhysics.Physics.Gravity.CosmologicalExample
