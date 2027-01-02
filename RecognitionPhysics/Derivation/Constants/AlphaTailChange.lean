import RecognitionPhysics.Derivation.Constants.AlphaSeriesLimits

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1)

/-- Signed change from the old to the new higher orders. -/
def changeSum (d e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (e (i + 2) - d (i + 2))

/-- A uniform bound on finite sums of absolute changes. -/
def Budget (d e : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ n, ∑ i ∈ Finset.range n, |e (i + 2) - d (i + 2)| ≤ r

theorem changeSum_eq (d e : ℕ → ℝ) (n : ℕ) :
    changeSum d e n = later e n - later d n := by
  rw [changeSum, Finset.sum_sub_distrib, later, later]

/-- An exact test allowing two different correction streams. -/
theorem changed_limit_iff {d e : ℕ → ℝ} {x y : ℝ} (he : e 1 = delta_1)
    (hp : Tendsto (precision d) atTop (nhds x)) :
    Tendsto (spectral e) atTop (nhds y) ↔
      Tendsto (changeSum d e) atTop (nhds (separation - (x-y))) := by
  rw [spectral_iff he]
  have h := (precision_iff d x).mp hp
  rw [← seed_difference, show AlphaHigherOrder.alpha_seed - firstOrder - (x - y) =
    (y-firstOrder) - (x-AlphaHigherOrder.alpha_seed) by ring]
  constructor
  · intro k
    exact Tendsto.congr (fun n => (changeSum_eq d e n).symm) (k.sub h)
  · intro k
    have q := k.add h
    rw [sub_add_cancel] at q
    exact Tendsto.congr (fun n => by rw [changeSum_eq, sub_add_cancel]) q

theorem cost_lower {d e : ℕ → ℝ} {x y r : ℝ} (he : e 1 = delta_1)
    (hp : Tendsto (precision d) atTop (nhds x))
    (hs : Tendsto (spectral e) atTop (nhds y)) (hb : Budget d e r) :
    |separation - (x-y)| ≤ r := by
  have h := ((changed_limit_iff he hp).mp hs).abs
  apply le_of_tendsto h
  exact Eventually.of_forall (fun n => le_trans (Finset.abs_sum_le_sum_abs _ _) (hb n))

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
