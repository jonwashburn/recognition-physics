import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedVerticalEdge
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianUpperRectangle

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianExtensionOneSidedVertical

open Complex Real Filter Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedVerticalEdge
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianVerticalEdgeLimit
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary
open scoped Interval Topology
noncomputable section

private theorem extension_eq_quotient_sub_principal_of_far_right
    {x t R y : ℝ} (hR : 0 ≤ R) (hgap : Real.cosh (2 * x) < Real.sinh (2 * R))
    (hplus : x < R) (hminus : -x < R) :
    gaussianRegularizedKernelExtension x t ((R : ℂ) + (y : ℂ) * I) =
      gaussianVerticalQuotient x R y t -
        WilsonYorGaussianRemovable.gaussianPlusResidueValue x t /
          ((R : ℂ) + (y : ℂ) * I - polePlus x) -
        WilsonYorGaussianRemovable.gaussianMinusResidueValue x t /
          ((R : ℂ) + (y : ℂ) * I - poleMinus x) := by
  have hzplus : (R : ℂ) + (y : ℂ) * I ≠ polePlus x := by
    intro hz
    have hr := congrArg Complex.re hz
    have hr' : R = x := by simpa [polePlus] using hr
    exact (ne_of_gt hplus) hr'
  have hzminus : (R : ℂ) + (y : ℂ) * I ≠ poleMinus x := by
    intro hz
    have hr := congrArg Complex.re hz
    have hr' : R = -x := by simpa [poleMinus] using hr
    exact (ne_of_gt hminus) hr'
  have hden : denominator x ((R : ℂ) + (y : ℂ) * I) ≠ 0 :=
    denominator_vertical_ne_zero hR hgap
  rw [gaussianRegularizedKernelExtension_eq_raw (t := t) hzplus hzminus hden]
  rfl

private theorem tendsto_principal_vertical_intervalIntegral
    (r p : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ => ∫ y in 0..v, r / ((R : ℂ) + (y : ℂ) * I - p))
      atTop (𝓝 0) := by
  have hden : Tendsto (fun R : ℝ => R - p.re) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-p.re) (tendsto_id (α := ℝ))
  have hg : Tendsto (fun R : ℝ => ‖r‖ * v / (R - p.re)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_gt_atTop p.re] with R hR
  have hpos : 0 < R - p.re := sub_pos.mpr hR
  have hpt : ∀ y ∈ Ι (0 : ℝ) v,
      ‖r / ((R : ℂ) + (y : ℂ) * I - p)‖ ≤ ‖r‖ / (R - p.re) := by
    intro y _
    rw [norm_div]
    apply div_le_div_of_nonneg_left (norm_nonneg r) hpos
    calc
      R - p.re = ((R : ℂ) + (y : ℂ) * I - p).re := by simp
      _ ≤ |((R : ℂ) + (y : ℂ) * I - p).re| := le_abs_self _
      _ ≤ ‖(R : ℂ) + (y : ℂ) * I - p‖ := Complex.abs_re_le_norm _
  calc
    ‖∫ y in 0..v, r / ((R : ℂ) + (y : ℂ) * I - p)‖ ≤ ‖r‖ / (R - p.re) * |v - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = ‖r‖ * v / (R - p.re) := by
      rw [sub_zero, abs_of_nonneg hv]
      ring

theorem tendsto_gaussianRegularizedKernelExtension_right_vertical_intervalIntegral_nhds_zero
    {x t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in 0..v,
        gaussianRegularizedKernelExtension x t ((R : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
  have hraw := tendsto_gaussianVerticalQuotient_oneSided_intervalIntegral_nhds_zero
    (x := x) (v := v) ht hv
  have hp := tendsto_principal_vertical_intervalIntegral
    (WilsonYorGaussianRemovable.gaussianPlusResidueValue x t) (polePlus x) hv
  have hm := tendsto_principal_vertical_intervalIntegral
    (WilsonYorGaussianRemovable.gaussianMinusResidueValue x t) (poleMinus x) hv
  have hsum := (hraw.sub hp).sub hm
  rw [sub_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  have hSinh : Tendsto (fun R : ℝ => Real.sinh (2 * R)) atTop atTop := by
    have htwo : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) (f := fun R : ℝ => R)
        (l := atTop) (by norm_num)).mpr tendsto_id
    have hsinh : Tendsto Real.sinh atTop atTop := by
      refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R)
        (f₂ := Real.sinh) ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact Real.self_le_sinh_iff.mpr hR
    exact hsinh.comp htwo
  have hgap : ∀ᶠ R : ℝ in atTop,
      Real.cosh (2 * x) < Real.sinh (2 * R) := by
    filter_upwards [hSinh.eventually (eventually_gt_atTop (Real.cosh (2 * x)))] with R hR
    exact hR
  filter_upwards [hgap, eventually_gt_atTop x, eventually_gt_atTop (-x)] with R hgapR hplusR hminusR
  have hR : 0 ≤ R := by
    by_cases hx : 0 ≤ x <;> linarith
  have hne : ∀ p : ℂ, p.re < R → ∀ y : ℝ, (R : ℂ) + (y : ℂ) * I - p ≠ 0 := by
    intro p hp y hz
    have hr := congrArg Complex.re hz
    simp at hr
    linarith
  have hplusRe : (polePlus x).re < R := by simpa [polePlus] using hplusR
  have hminusRe : (poleMinus x).re < R := by simpa [poleMinus] using hminusR
  have hq : IntervalIntegrable (fun y : ℝ => gaussianVerticalQuotient x R y t) MeasureTheory.volume 0 v := by
    have hcont : ContinuousOn (fun y : ℝ => gaussianVerticalQuotient x R y t)
        (uIcc 0 v) := by
      change ContinuousOn
        (fun y : ℝ => gaussianContourNumerator t ((R : ℂ) + (y : ℂ) * I) /
          denominator x ((R : ℂ) + (y : ℂ) * I)) (uIcc 0 v)
      apply ContinuousOn.div₀
      · unfold gaussianContourNumerator
        fun_prop
      · unfold denominator
        fun_prop
      · intro y _
        exact denominator_vertical_ne_zero hR hgapR
    exact hcont.intervalIntegrable
  have hprin : ∀ (r p : ℂ), p.re < R →
      IntervalIntegrable (fun y : ℝ => r / ((R : ℂ) + (y : ℂ) * I - p)) MeasureTheory.volume 0 v := by
    intro r p hp
    have hcont : ContinuousOn (fun y : ℝ => r / ((R : ℂ) + (y : ℂ) * I - p)) (uIcc 0 v) := by
      apply ContinuousOn.div₀ continuousOn_const
      · fun_prop
      · intro y _
        exact hne p hp y
    exact hcont.intervalIntegrable
  rw [← intervalIntegral.integral_sub hq (hprin _ _ hplusRe),
    ← intervalIntegral.integral_sub (hq.sub (hprin _ _ hplusRe)) (hprin _ _ hminusRe)]
  apply intervalIntegral.integral_congr
  intro y _
  exact (extension_eq_quotient_sub_principal_of_far_right hR hgapR hplusR hminusR).symm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianExtensionOneSidedVertical
