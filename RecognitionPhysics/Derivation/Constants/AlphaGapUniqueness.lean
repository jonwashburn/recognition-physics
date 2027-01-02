import RecognitionPhysics.Derivation.Constants.AlphaExponentialForm

namespace RecognitionPhysics.Derivation.Constants.AlphaExponentialForm

/-- A positive differentiable curve with the stated seed and log slope
is the public inverse coupling as a function of the gap. -/
theorem gap_curve_unique {g : ℝ → ℝ} (h0 : g 0 = alpha_seed)
    (hp : ∀ x, 0 < g x) (hd : Differentiable ℝ g)
    (hs : ∀ x, deriv (fun y => Real.log (g y)) x = -(1 / alpha_seed))
    (x : ℝ) : g x = alphaInv_of_gap x := by
  let f : ℝ → ℝ := fun t => Real.log (g t) - t * (-(1 / alpha_seed))
  have hz : ∀ t, HasDerivAt f 0 t := by
    intro t
    have ha : HasDerivAt (fun y => Real.log (g y)) (-(1 / alpha_seed)) t := by
      rw [← hs t]
      exact ((hd t).log (hp t).ne').hasDerivAt
    have hb : HasDerivAt (fun y : ℝ => y * (-(1 / alpha_seed))) (-(1 / alpha_seed)) t := by
      simpa using (hasDerivAt_id' t).mul_const (-(1 / alpha_seed))
    have hzsub := ha.sub hb
    rw [sub_self] at hzsub
    exact hzsub
  have hc := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) x 0
  have hlog : Real.log (g x) = Real.log alpha_seed + -(x / alpha_seed) := by
    simp only [f, h0, zero_mul, sub_zero] at hc
    rw [sub_eq_iff_eq_add.mp hc]
    ring
  rw [← Real.exp_log (hp x), hlog, Real.exp_add, Real.exp_log alpha_seed_positive]
  rfl

/-- The converse with the original smoothness hypothesis. -/
theorem exponential_form_proved : exponential_form_from_constant_log_derivative := by
  intro g h0 hp hd hs x
  exact gap_curve_unique h0 hp (hd.differentiable (by simp)) hs x

/-- The specified gap fixes the value for every curve satisfying the same inputs. -/
theorem gap_value_unique {g : ℝ → ℝ} (h0 : g 0 = alpha_seed)
    (hp : ∀ x, 0 < g x) (hd : Differentiable ℝ g)
    (hs : ∀ x, deriv (fun y => Real.log (g y)) x = -(1 / alpha_seed)) :
    g f_gap = alphaInv :=
  (gap_curve_unique h0 hp hd hs f_gap).trans alphaInv_of_gap_at_canonical

end RecognitionPhysics.Derivation.Constants.AlphaExponentialForm
