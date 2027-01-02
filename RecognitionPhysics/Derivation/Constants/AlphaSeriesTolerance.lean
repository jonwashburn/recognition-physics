import RecognitionPhysics.Derivation.Constants.AlphaSeriesWindows

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1 CODATA_alpha_inv)
open ExternalAnchors

theorem least_radius {p : ℕ → ℝ} (h1 : p 1 = delta_1) {n : ℕ} (hn : 1 ≤ n)
    (a r : ℝ) :
    (∃ d : ℕ → ℝ, (∀ j ≤ n, d j = p j) ∧ FitsBoth d a a r r) ↔
      separation / 2 ≤ r := by
  have hp := separation_pos
  constructor
  · rintro ⟨d,e,h⟩
    have k := necessary ((e 1 hn).trans h1) h
    rw [sub_self, sub_zero, abs_of_pos hp] at k
    linarith only [k]
  · intro h
    have u : 0 ≤ r := by linarith
    rw [joint_windows h1 hn u u, sub_self, sub_zero, abs_of_pos hp]
    linarith only [h]

theorem tight_values {d : ℕ → ℝ} (hd : d 1 = delta_1) {a x y : ℝ}
    (hp : Tendsto (precision d) atTop (nhds x)) (hs : Tendsto (spectral d) atTop (nhds y))
    (hx : |x-a| ≤ separation/2) (hy : |y-a| ≤ separation/2) :
    x = a + separation/2 ∧ y = a - separation/2 := by
  have e := ((joint_limit_iff d 0 0 x y).mp ⟨hp,hs⟩).2
  rw [hd] at e
  change x-y = separation at e
  rw [abs_le] at hx hy
  constructor <;> linarith

theorem radius_interval :
    0.6008955935099 < separation/2 ∧ separation/2 < 0.6008955935101 := by
  obtain ⟨a,b⟩ := separation_interval
  constructor <;> linarith

/-- The two supplied reference numerals differ, but that difference
does not remove the incompatibility. -/
theorem distinct_references {d : ℕ → ℝ} (hd : d 1 = delta_1) {u v : ℝ}
    (h : FitsBoth d CODATA_alpha_inv alpha_inv_CODATA u v) :
    1.2017911580198 < u + v := by
  have k := necessary hd h
  rw [reference_shift] at k
  linarith only [le_trans (le_abs_self _) k,separation_interval.1]

theorem outside_three_widths {d : ℕ → ℝ} (hd : d 1 = delta_1) :
    ¬ FitsBoth d CODATA_alpha_inv alpha_inv_CODATA
      (3 * alpha_inv_CODATA_uncertainty) (3 * alpha_inv_CODATA_uncertainty) := by
  intro h
  have k := distinct_references hd h
  norm_num [alpha_inv_CODATA_uncertainty] at k

theorem reference_in_window :
    alpha_inv_bounds.lower < CODATA_alpha_inv ∧ CODATA_alpha_inv < alpha_inv_bounds.upper := by
  norm_num [alpha_inv_bounds,CODATA_alpha_inv]

theorem no_common_window {d : ℕ → ℝ} (hd : d 1 = delta_1) {x y : ℝ}
    (hp : Tendsto (precision d) atTop (nhds x)) (hs : Tendsto (spectral d) atTop (nhds y))
    (hx : x ∈ Set.Icc alpha_inv_bounds.lower alpha_inv_bounds.upper) :
    y < alpha_inv_bounds.lower := by
  have e := ((joint_limit_iff d 0 0 x y).mp ⟨hp,hs⟩).2
  rw [hd] at e
  change x-y = separation at e
  have k := hx.2
  norm_num [alpha_inv_bounds] at k ⊢
  linarith only [k,e,separation_interval.1]

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
