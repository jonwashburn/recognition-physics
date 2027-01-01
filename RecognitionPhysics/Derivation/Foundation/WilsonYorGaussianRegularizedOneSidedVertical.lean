import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedVerticalTail
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedVerticalEdge
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedPrincipalPart

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedOneSidedVertical

open Complex Real Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianAnalyticRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianVerticalEdgeLimit
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedVerticalEdge
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianPrincipalPartVerticalTail
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianOneSidedPrincipalPart
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedVerticalTail
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary
open RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy
open scoped Interval Topology
noncomputable section

private theorem principalPartVerticalQuotient_ne_zero_den_one_sided
    {p : ℂ} {R y : ℝ} (hR : p.re < R) :
    ((R : ℂ) + (y : ℂ) * I) - p ≠ 0 := by
  intro hz
  have h := abs_re_le_norm (((R : ℂ) + (y : ℂ) * I) - p)
  have hre : (((R : ℂ) + (y : ℂ) * I) - p).re = R - p.re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hzero : R - p.re = 0 := by
    calc
      R - p.re = (((R : ℂ) + (y : ℂ) * I) - p).re := hre.symm
      _ = 0 := by rw [hz]; simp
  linarith

private theorem vertical_point_ne_pole_of_re_lt
    {p : ℂ} {R y : ℝ} (hR : p.re < R) :
    ((R : ℂ) + (y : ℂ) * I) ≠ p := by
  intro hz
  have hre : (((R : ℂ) + (y : ℂ) * I) - p).re = R - p.re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hzero : R - p.re = 0 := by
    calc
      R - p.re = (((R : ℂ) + (y : ℂ) * I) - p).re := hre.symm
      _ = 0 := by rw [hz]; simp
  linarith

private theorem intervalIntegrable_gaussianVerticalQuotient_one_sided
    {x t R v : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    IntervalIntegrable (fun y : ℝ => gaussianVerticalQuotient x R y t)
      volume 0 v := by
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
    · intro y hy
      exact denominator_vertical_ne_zero hR hgap
  exact hcont.intervalIntegrable

private theorem intervalIntegrable_principalPartVerticalQuotient_one_sided
    {r p : ℂ} {R v : ℝ} (hv : 0 ≤ v) (hR : p.re < R) :
    IntervalIntegrable (fun y : ℝ => principalPartVerticalQuotient r p R y)
      volume 0 v := by
  have hcont : ContinuousOn
      (fun y : ℝ => principalPartVerticalQuotient r p R y) (uIcc 0 v) := by
    change ContinuousOn
      (fun y : ℝ => (r : ℂ) /
        (((R : ℂ) + (y : ℂ) * I) - p)) (uIcc 0 v)
    apply ContinuousOn.div₀
    · fun_prop
    · fun_prop
    · intro y hy
      exact principalPartVerticalQuotient_ne_zero_den_one_sided hR
  exact hcont.intervalIntegrable

theorem integral_gaussianRegularizedVertical_eq_sub_one_sided
    {x t R v : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R))
    (hplus : (polePlus x).re < R) (hminus : (poleMinus x).re < R) :
    (∫ y in 0..v, gaussianRegularizedVerticalQuotient x t R y) =
      (∫ y in 0..v, gaussianVerticalQuotient x R y t) -
        (∫ y in 0..v,
          principalPartVerticalQuotient (gaussianPlusResidueValue x t)
            (polePlus x) R y) -
        (∫ y in 0..v,
          principalPartVerticalQuotient (gaussianMinusResidueValue x t)
            (poleMinus x) R y) := by
  have hg := intervalIntegrable_gaussianVerticalQuotient_one_sided ht hR hv hgap
  have hp := intervalIntegrable_principalPartVerticalQuotient_one_sided
    (r := gaussianPlusResidueValue x t) (p := polePlus x) hv hplus
  have hm := intervalIntegrable_principalPartVerticalQuotient_one_sided
    (r := gaussianMinusResidueValue x t) (p := poleMinus x) hv hminus
  have hgp : IntervalIntegrable
      (fun y : ℝ => gaussianVerticalQuotient x R y t -
        principalPartVerticalQuotient (gaussianPlusResidueValue x t)
          (polePlus x) R y) volume 0 v := hg.sub hp
  change (∫ y in 0..v,
      gaussianVerticalQuotient x R y t -
        principalPartVerticalQuotient (gaussianPlusResidueValue x t)
          (polePlus x) R y -
        principalPartVerticalQuotient (gaussianMinusResidueValue x t)
          (poleMinus x) R y) = _
  rw [intervalIntegral.integral_sub hgp hm,
    intervalIntegral.integral_sub hg hp]

private theorem tendsto_real_sinh_two_atTop_one_sided :
    Tendsto (fun R : ℝ => Real.sinh (2 * R)) atTop atTop := by
  have htwo : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) (f := fun R : ℝ => R)
      (l := atTop) (by norm_num)).mpr tendsto_id
  have hsinh : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R)
      (f₂ := Real.sinh) ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact Real.self_le_sinh_iff.mpr hR
  exact hsinh.comp htwo

theorem tendsto_gaussianRegularizedVerticalQuotient_oneSided_intervalIntegral_nhds_zero
    {x t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in 0..v, gaussianRegularizedVerticalQuotient x t R y) atTop (𝓝 0) := by
  have hg := tendsto_gaussianVerticalQuotient_oneSided_intervalIntegral_nhds_zero
    (x := x) (v := v) ht hv
  have hp := tendsto_principalPartVerticalQuotient_oneSided_intervalIntegral_nhds_zero
    (r := gaussianPlusResidueValue x t) (p := polePlus x) hv
  have hm := tendsto_principalPartVerticalQuotient_oneSided_intervalIntegral_nhds_zero
    (r := gaussianMinusResidueValue x t) (p := poleMinus x) hv
  have hsum : Tendsto (fun R : ℝ =>
      (∫ y in 0..v, gaussianVerticalQuotient x R y t) -
        (∫ y in 0..v,
          principalPartVerticalQuotient (gaussianPlusResidueValue x t)
            (polePlus x) R y) -
        (∫ y in 0..v,
          principalPartVerticalQuotient (gaussianMinusResidueValue x t)
            (poleMinus x) R y)) atTop (𝓝 0) := by
    simpa using (hg.sub hp).sub hm
  have hgap : ∀ᶠ R : ℝ in atTop,
      Real.cosh (2 * x) < Real.sinh (2 * R) := by
    filter_upwards [tendsto_real_sinh_two_atTop_one_sided.eventually
      (eventually_gt_atTop (Real.cosh (2 * x)))] with R hR
    exact hR
  have hR0 : ∀ᶠ R : ℝ in atTop, 0 ≤ R := eventually_ge_atTop 0
  have hplus : ∀ᶠ R : ℝ in atTop, (polePlus x).re < R := by
    filter_upwards [eventually_gt_atTop x] with R hR
    simpa [polePlus] using hR
  have hminus : ∀ᶠ R : ℝ in atTop, (poleMinus x).re < R := by
    filter_upwards [eventually_gt_atTop (-x)] with R hR
    simpa [poleMinus] using hR
  refine hsum.congr' ?_
  filter_upwards [hgap, hR0, hplus, hminus] with R hgapR hR0R hplusR hminusR
  exact (integral_gaussianRegularizedVertical_eq_sub_one_sided ht hR0R hv hgapR
    hplusR hminusR).symm

theorem tendsto_gaussianRegularizedKernelExtension_right_vertical_oneSided_nhds_zero
    {x t v : ℝ} (hx : x ≠ 0) (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in 0..v,
        gaussianRegularizedKernelExtension x t ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
  have hreg := tendsto_gaussianRegularizedVerticalQuotient_oneSided_intervalIntegral_nhds_zero
    (x := x) (t := t) (v := v) ht hv
  have hgap : ∀ᶠ R : ℝ in atTop,
      Real.cosh (2 * x) < Real.sinh (2 * R) := by
    filter_upwards [tendsto_real_sinh_two_atTop_one_sided.eventually
      (eventually_gt_atTop (Real.cosh (2 * x)))] with R hR
    exact hR
  have hR0 : ∀ᶠ R : ℝ in atTop, 0 ≤ R := eventually_ge_atTop 0
  have hplus : ∀ᶠ R : ℝ in atTop, (polePlus x).re < R := by
    filter_upwards [eventually_gt_atTop x] with R hR
    simpa [polePlus] using hR
  have hminus : ∀ᶠ R : ℝ in atTop, (poleMinus x).re < R := by
    filter_upwards [eventually_gt_atTop (-x)] with R hR
    simpa [poleMinus] using hR
  refine hreg.congr' ?_
  filter_upwards [hgap, hR0, hplus, hminus] with R hgapR hR0R hplusR hminusR
  apply intervalIntegral.integral_congr
  intro y hy
  have hden := denominator_vertical_ne_zero (x := x) (R := R) (y := y) hR0R hgapR
  have hzplus : ((R : ℂ) + (y : ℂ) * I) ≠ polePlus x :=
    vertical_point_ne_pole_of_re_lt hplusR
  have hzminus : ((R : ℂ) + (y : ℂ) * I) ≠ poleMinus x :=
    vertical_point_ne_pole_of_re_lt hminusR
  have hext := gaussianRegularizedKernelExtension_eq_raw
    (x := x) (t := t) (z := (R : ℂ) + (y : ℂ) * I)
    hzplus hzminus hden
  simpa [gaussianRegularizedVerticalQuotient] using hext.symm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedOneSidedVertical
