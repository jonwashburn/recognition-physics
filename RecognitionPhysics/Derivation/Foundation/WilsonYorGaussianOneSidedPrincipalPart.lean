import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianPrincipalPartVerticalTail

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedPrincipalPart

open Complex Real Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianPrincipalPartVerticalTail
open scoped Interval Topology
noncomputable section

private theorem norm_vertical_pole_sub_lower_one_sided {p : ℂ} {R y : ℝ}
    (hR : p.re < R) :
    R - p.re ≤ ‖((R : ℂ) + (y : ℂ) * I) - p‖ := by
  have h := abs_re_le_norm (((R : ℂ) + (y : ℂ) * I) - p)
  have hre : (((R : ℂ) + (y : ℂ) * I) - p).re = R - p.re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [hre, abs_of_pos (sub_pos.mpr hR)] at h
  exact h

private theorem principalPartVerticalQuotient_ne_zero_den_one_sided
    {p : ℂ} {R y : ℝ} (hR : p.re < R) :
    ((R : ℂ) + (y : ℂ) * I) - p ≠ 0 := by
  intro hz
  have h := norm_vertical_pole_sub_lower_one_sided (p := p) (R := R) (y := y) hR
  rw [hz, norm_zero] at h
  linarith

theorem norm_principalPartVerticalQuotient_oneSided_intervalIntegral_le
    {r p : ℂ} {R v : ℝ} (hv : 0 ≤ v) (hR : p.re < R) :
    ‖∫ y in 0..v, principalPartVerticalQuotient r p R y‖ ≤
      v * ‖r‖ / (R - p.re) := by
  let c : ℝ := ‖r‖ / (R - p.re)
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (norm_nonneg _) (sub_pos.mpr hR).le
  have hcont : ContinuousOn (fun y : ℝ => principalPartVerticalQuotient r p R y)
      (uIcc 0 v) := by
    change ContinuousOn
      (fun y : ℝ => (r : ℂ) / (((R : ℂ) + (y : ℂ) * I) - p)) (uIcc 0 v)
    apply ContinuousOn.div₀
    · fun_prop
    · fun_prop
    · intro y hy
      exact principalPartVerticalQuotient_ne_zero_den_one_sided hR
  have hci : IntervalIntegrable (fun _ : ℝ => c) volume 0 v := intervalIntegrable_const
  have hbound : ∀ᵐ y ∂volume.restrict (Ι 0 v),
      ‖principalPartVerticalQuotient r p R y‖ ≤ c := by
    filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with y hy
    have hden := norm_vertical_pole_sub_lower_one_sided (p := p) (R := R) (y := y) hR
    have hnorm : ‖principalPartVerticalQuotient r p R y‖ =
        ‖r‖ / ‖((R : ℂ) + (y : ℂ) * I) - p‖ := by
      simp [principalPartVerticalQuotient, norm_div]
    rw [hnorm]
    exact div_le_div₀ (norm_nonneg r) le_rfl (sub_pos.mpr hR) hden
  have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le hbound hci
  calc
    ‖∫ y in 0..v, principalPartVerticalQuotient r p R y‖ ≤
        ‖∫ _y in 0..v, c‖ := hnorm
    _ = v * c := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul, abs_of_nonneg hv, abs_of_nonneg hc]
    _ = v * ‖r‖ / (R - p.re) := by
      simp [c]
      ring

theorem tendsto_principalPartVerticalQuotient_oneSided_intervalIntegral_nhds_zero
    {r p : ℂ} {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in 0..v, principalPartVerticalQuotient r p R y) atTop (𝓝 0) := by
  have hden : Tendsto (fun R : ℝ => R - p.re) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R / 2)
      (f₂ := fun R : ℝ => R - p.re) ?_
      (by
        simpa [div_eq_mul_inv, mul_comm] using
          ((tendsto_const_mul_atTop_of_pos (r := (1 / 2 : ℝ))
            (f := fun R : ℝ => R) (l := atTop) (by norm_num)).mpr tendsto_id))
    filter_upwards [eventually_ge_atTop (2 * p.re)] with R hR
    linarith
  have hscalar : Tendsto (fun R : ℝ => v * ‖r‖ / (R - p.re)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hnorm : Tendsto (fun R : ℝ => ‖∫ y in 0..v,
      principalPartVerticalQuotient r p R y‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun R : ℝ => ‖∫ y in 0..v, principalPartVerticalQuotient r p R y‖)
      (g := fun _ : ℝ => 0) (h := fun R : ℝ => v * ‖r‖ / (R - p.re))
      tendsto_const_nhds hscalar ?_ ?_
    · exact Filter.Eventually.of_forall (fun R => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop p.re] with R hR
      exact norm_principalPartVerticalQuotient_oneSided_intervalIntegral_le hv hR
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedPrincipalPart
