import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftVertical

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftExtension

open Complex Real Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianLeftVerticalEdge
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftVertical
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianDenominatorBound
open RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy
open scoped Interval Topology
noncomputable section

private theorem denominator_left_eq_positive_reflection
    {x R y : ℝ} :
    denominator x ((-R : ℂ) + (y : ℂ) * I) =
      denominator x ((R : ℂ) + ((-y : ℂ) * I)) := by
  have hz : (-R : ℂ) + (y : ℂ) * I =
      -((R : ℂ) + ((-y : ℂ) * I)) := by
    push_cast
    ring
  rw [hz]
  unfold denominator
  rw [show (2 : ℂ) * -((R : ℂ) + ((-y : ℂ) * I)) =
      -(2 * ((R : ℂ) + ((-y : ℂ) * I))) by ring]
  rw [Complex.cosh_neg]

private theorem denominator_left_ne_zero
    {x R y : ℝ} (hR : 0 ≤ R)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    denominator x ((-R : ℂ) + (y : ℂ) * I) ≠ 0 := by
  rw [denominator_left_eq_positive_reflection]
  simpa only [ofReal_neg] using
    (denominator_vertical_ne_zero (x := x) (R := R) (y := -y) hR hgap)

private theorem left_vertical_point_ne_pole_of_re_lt
    {p : ℂ} {R y : ℝ} (hR : -R < p.re) :
    ((-R : ℂ) + (y : ℂ) * I) ≠ p := by
  intro hz
  have hre : (((-R : ℂ) + (y : ℂ) * I) - p).re = -R - p.re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hzero : -R - p.re = 0 := by
    calc
      -R - p.re = (((-R : ℂ) + (y : ℂ) * I) - p).re := hre.symm
      _ = 0 := by rw [hz]; simp
  linarith

theorem tendsto_gaussianRegularizedKernelExtension_left_vertical_oneSided_nhds_zero
    {x t v : ℝ} (hx : x ≠ 0) (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in 0..v,
        gaussianRegularizedKernelExtension x t ((-R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
  have hreg :=
    tendsto_gaussianRegularizedLeftVerticalQuotient_intervalIntegral_nhds_zero
      (x := x) (t := t) (v := v) ht hv
  have hgap : ∀ᶠ R : ℝ in atTop,
      Real.cosh (2 * x) < Real.sinh (2 * R) := by
    have hs : Tendsto (fun R : ℝ => Real.sinh (2 * R)) atTop atTop := by
      have htwo : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) (f := fun R : ℝ => R)
          (l := atTop) (by norm_num)).mpr tendsto_id
      have hsinh : Tendsto Real.sinh atTop atTop := by
        refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R)
          (f₂ := Real.sinh) ?_ tendsto_id
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        exact Real.self_le_sinh_iff.mpr hR
      exact hsinh.comp htwo
    filter_upwards [hs.eventually (eventually_gt_atTop (Real.cosh (2 * x)))]
      with R hR
    exact hR
  have hR0 : ∀ᶠ R : ℝ in atTop, 0 ≤ R := eventually_ge_atTop 0
  have hplus : ∀ᶠ R : ℝ in atTop, -R < (polePlus x).re := by
    filter_upwards [eventually_gt_atTop (-x)] with R hR
    have hR' : -R < x := by linarith
    simpa [polePlus] using hR'
  have hminus : ∀ᶠ R : ℝ in atTop, -R < (poleMinus x).re := by
    filter_upwards [eventually_gt_atTop x] with R hR
    have hR' : -R < -x := by linarith
    simpa [poleMinus] using hR'
  refine hreg.congr' ?_
  filter_upwards [hgap, hR0, hplus, hminus] with R hgapR hR0R hplusR hminusR
  apply intervalIntegral.integral_congr
  intro y hy
  have hden := denominator_left_ne_zero (x := x) (R := R) (y := y) hR0R hgapR
  have hzplus : ((-R : ℂ) + (y : ℂ) * I) ≠ polePlus x :=
    left_vertical_point_ne_pole_of_re_lt hplusR
  have hzminus : ((-R : ℂ) + (y : ℂ) * I) ≠ poleMinus x :=
    left_vertical_point_ne_pole_of_re_lt hminusR
  have hext := gaussianRegularizedKernelExtension_eq_raw
    (x := x) (t := t) (z := (-R : ℂ) + (y : ℂ) * I)
    hzplus hzminus hden
  simpa [gaussianRegularizedLeftVerticalQuotient] using hext.symm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftExtension
