import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianLeftVerticalEdge

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftVertical

open Complex Real Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianLeftVerticalEdge
open RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianDenominatorBound
open scoped Interval Topology
noncomputable section

def gaussianRegularizedLeftVerticalQuotient (x t R y : ℝ) : ℂ :=
  regularizedKernel (gaussianContourNumerator t) x
    (gaussianPlusResidueValue x t) (gaussianMinusResidueValue x t)
    ((-R : ℂ) + (y : ℂ) * I)

def principalPartLeftVerticalQuotient (r p : ℂ) (R y : ℝ) : ℂ :=
  r / (((-R : ℂ) + (y : ℂ) * I) - p)

private theorem denominator_left_eq_positive_reflection'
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

private theorem norm_denominator_left_lower'
    {x R y : ℝ} (hR : 0 ≤ R) :
    Real.sinh (2 * R) - Real.cosh (2 * x) ≤
      ‖denominator x ((-R : ℂ) + (y : ℂ) * I)‖ := by
  rw [denominator_left_eq_positive_reflection']
  simpa only [ofReal_neg] using
    (norm_denominator_vertical_lower (x := x) (R := R) (y := -y) hR)

private theorem denominator_left_ne_zero'
    {x R y : ℝ} (hR : 0 ≤ R)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    denominator x ((-R : ℂ) + (y : ℂ) * I) ≠ 0 := by
  intro hz
  have h := norm_denominator_left_lower' (x := x) (R := R) (y := y) hR
  rw [hz, norm_zero] at h
  linarith

private theorem vertical_point_ne_pole_of_left_re_lt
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

private theorem principalPart_left_norm_lower
    {p : ℂ} {R y : ℝ} (hR : -R < p.re) :
    R + p.re ≤ ‖((-R : ℂ) + (y : ℂ) * I) - p‖ := by
  have h := abs_re_le_norm (((-R : ℂ) + (y : ℂ) * I) - p)
  have hre : (((-R : ℂ) + (y : ℂ) * I) - p).re = -R - p.re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [hre, abs_of_neg (by linarith)] at h
  linarith

private theorem intervalIntegrable_gaussianLeftVerticalQuotient
    {x t R v : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    IntervalIntegrable (fun y : ℝ => gaussianLeftVerticalQuotient x R y t)
      volume 0 v := by
  have hcont : ContinuousOn (fun y : ℝ => gaussianLeftVerticalQuotient x R y t)
      (uIcc 0 v) := by
    change ContinuousOn
      (fun y : ℝ => gaussianContourNumerator t ((-R : ℂ) + (y : ℂ) * I) /
        denominator x ((-R : ℂ) + (y : ℂ) * I)) (uIcc 0 v)
    apply ContinuousOn.div₀
    · unfold gaussianContourNumerator
      fun_prop
    · unfold denominator
      fun_prop
    · intro y hy
      exact denominator_left_ne_zero' hR hgap
  exact hcont.intervalIntegrable

private theorem intervalIntegrable_principalPart_left
    {r p : ℂ} {R v : ℝ} (hv : 0 ≤ v) (hR : -R < p.re) :
    IntervalIntegrable
      (fun y : ℝ => principalPartLeftVerticalQuotient r p R y) volume 0 v := by
  have hcont : ContinuousOn
      (fun y : ℝ => principalPartLeftVerticalQuotient r p R y) (uIcc 0 v) := by
    change ContinuousOn
      (fun y : ℝ => (r : ℂ) /
        (((-R : ℂ) + (y : ℂ) * I) - p)) (uIcc 0 v)
    apply ContinuousOn.div₀
    · fun_prop
    · fun_prop
    · intro y hy
      exact sub_ne_zero.mpr (vertical_point_ne_pole_of_left_re_lt hR)
  exact hcont.intervalIntegrable

private theorem norm_principalPart_left_intervalIntegral_le
    {r p : ℂ} {R v : ℝ} (hv : 0 ≤ v) (hR : -R < p.re) :
    ‖∫ y in 0..v, principalPartLeftVerticalQuotient r p R y‖ ≤
      v * ‖r‖ / (R + p.re) := by
  let c : ℝ := ‖r‖ / (R + p.re)
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (norm_nonneg _) (by linarith)
  have hi := intervalIntegrable_principalPart_left (r := r) (p := p) hv hR
  have hbound : ∀ᵐ y ∂volume.restrict (Ι 0 v),
      ‖principalPartLeftVerticalQuotient r p R y‖ ≤ c := by
    filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with y hy
    have hden := principalPart_left_norm_lower (p := p) (R := R) (y := y) hR
    have hnorm : ‖principalPartLeftVerticalQuotient r p R y‖ =
        ‖r‖ / ‖((-R : ℂ) + (y : ℂ) * I) - p‖ := by
      simp [principalPartLeftVerticalQuotient]
    rw [hnorm]
    exact div_le_div₀ (norm_nonneg _) le_rfl (by linarith) hden
  have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le hbound
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume 0 v)
  calc
    ‖∫ y in 0..v, principalPartLeftVerticalQuotient r p R y‖ ≤
        ‖∫ _y in 0..v, c‖ := hnorm
    _ = v * c := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul, abs_of_nonneg hv, abs_of_nonneg hc]
    _ = v * ‖r‖ / (R + p.re) := by simp [c]; ring

private theorem tendsto_principalPart_left_intervalIntegral_nhds_zero
    {r p : ℂ} {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in 0..v, principalPartLeftVerticalQuotient r p R y) atTop (𝓝 0) := by
  have hden : Tendsto (fun R : ℝ => R + p.re) atTop atTop := by
    have hhalf : Tendsto (fun R : ℝ => R / 2) atTop atTop := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((tendsto_const_mul_atTop_of_pos (r := (1 / 2 : ℝ))
          (f := fun R : ℝ => R) (l := atTop) (by norm_num)).mpr tendsto_id)
    refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R / 2)
      (f₂ := fun R : ℝ => R + p.re) ?_ hhalf
    filter_upwards [eventually_ge_atTop (-2 * p.re)] with R hR
    linarith
  have hscalar : Tendsto (fun R : ℝ => v * ‖r‖ / (R + p.re)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hnorm : Tendsto (fun R : ℝ => ‖∫ y in 0..v,
      principalPartLeftVerticalQuotient r p R y‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun R : ℝ => ‖∫ y in 0..v, principalPartLeftVerticalQuotient r p R y‖)
      (g := fun _ : ℝ => 0) (h := fun R : ℝ => v * ‖r‖ / (R + p.re))
      tendsto_const_nhds hscalar (Filter.Eventually.of_forall (fun R => norm_nonneg _)) ?_
    filter_upwards [eventually_gt_atTop (-p.re)] with R hR
    have hR' : -R < p.re := by linarith
    exact norm_principalPart_left_intervalIntegral_le hv hR'
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

theorem tendsto_gaussianRegularizedLeftVerticalQuotient_intervalIntegral_nhds_zero
    {x t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in 0..v, gaussianRegularizedLeftVerticalQuotient x t R y) atTop (𝓝 0) := by
  have hg := tendsto_gaussianLeftVerticalQuotient_intervalIntegral_nhds_zero
    (x := x) (v := v) (t := t) ht hv
  have hp := tendsto_principalPart_left_intervalIntegral_nhds_zero
    (r := gaussianPlusResidueValue x t) (p := polePlus x) hv
  have hm := tendsto_principalPart_left_intervalIntegral_nhds_zero
    (r := gaussianMinusResidueValue x t) (p := poleMinus x) hv
  have hsum : Tendsto (fun R : ℝ =>
      (∫ y in 0..v, gaussianLeftVerticalQuotient x R y t) -
        (∫ y in 0..v, principalPartLeftVerticalQuotient
          (gaussianPlusResidueValue x t) (polePlus x) R y) -
        (∫ y in 0..v, principalPartLeftVerticalQuotient
          (gaussianMinusResidueValue x t) (poleMinus x) R y)) atTop (𝓝 0) := by
    simpa using (hg.sub hp).sub hm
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
    filter_upwards [hs.eventually (eventually_gt_atTop (Real.cosh (2 * x)))] with R hR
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
  have hformula : ∀ᶠ R : ℝ in atTop,
      (∫ y in 0..v, gaussianRegularizedLeftVerticalQuotient x t R y) =
      (∫ y in 0..v, gaussianLeftVerticalQuotient x R y t) -
        (∫ y in 0..v, principalPartLeftVerticalQuotient
          (gaussianPlusResidueValue x t) (polePlus x) R y) -
        (∫ y in 0..v, principalPartLeftVerticalQuotient
          (gaussianMinusResidueValue x t) (poleMinus x) R y) := by
    filter_upwards [hgap, hR0, hplus, hminus] with R hgapR hR0R hplusR hminusR
    have hg' := intervalIntegrable_gaussianLeftVerticalQuotient ht hR0R hv hgapR
    have hp' := intervalIntegrable_principalPart_left (r := gaussianPlusResidueValue x t)
      (p := polePlus x) hv hplusR
    have hm' := intervalIntegrable_principalPart_left (r := gaussianMinusResidueValue x t)
      (p := poleMinus x) hv hminusR
    have hgp : IntervalIntegrable
        (fun y : ℝ => gaussianLeftVerticalQuotient x R y t -
          principalPartLeftVerticalQuotient (gaussianPlusResidueValue x t)
            (polePlus x) R y) volume 0 v := hg'.sub hp'
    change (∫ y in 0..v,
      gaussianLeftVerticalQuotient x R y t -
        principalPartLeftVerticalQuotient (gaussianPlusResidueValue x t)
          (polePlus x) R y -
        principalPartLeftVerticalQuotient (gaussianMinusResidueValue x t)
          (poleMinus x) R y) = _
    rw [intervalIntegral.integral_sub hgp hm',
      intervalIntegral.integral_sub hg' hp']
  refine hsum.congr' ?_
  filter_upwards [hformula] with R hR
  exact hR.symm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftVertical
