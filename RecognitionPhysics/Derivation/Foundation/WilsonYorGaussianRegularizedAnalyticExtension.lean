import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianAnalyticRemovable
import RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension

open Complex
open Filter
open Set
open scoped Topology
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianAnalyticRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy

private theorem polePlus_ne_poleMinus {x : ℝ} (hx : x ≠ 0) :
    polePlus x ≠ poleMinus x := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [polePlus, poleMinus] at hr
  apply hx
  linarith

private theorem dslope_denominator_eq_plus_quotient {x : ℝ} {z : ℂ}
    (hz : z ≠ polePlus x) :
    dslope (denominator x) (polePlus x) z = plusDenominatorQuotient x z := by
  rw [dslope_of_ne _ hz, slope, denominator_polePlus]
  simp only [vsub_eq_sub, sub_zero, smul_eq_mul, plusDenominatorQuotient, div_eq_mul_inv]
  ring

private theorem dslope_denominator_eq_minus_quotient {x : ℝ} {z : ℂ}
    (hz : z ≠ poleMinus x) :
    dslope (denominator x) (poleMinus x) z = minusDenominatorQuotient x z := by
  rw [dslope_of_ne _ hz, slope, denominator_poleMinus]
  simp only [vsub_eq_sub, sub_zero, smul_eq_mul, minusDenominatorQuotient, div_eq_mul_inv]
  ring

private theorem plus_slope_eq_raw_sub_principal {x t : ℝ} {z : ℂ}
    (hzPlus : z ≠ polePlus x) (hzMinus : z ≠ poleMinus x)
    (hden : denominator x z ≠ 0) :
    dslope (gaussianPlusResidueExtension x t) (polePlus x) z =
      gaussianContourNumerator t z / denominator x z -
        gaussianPlusResidueValue x t / (z - polePlus x) := by
  rw [dslope_of_ne _ hzPlus, slope]
  rw [gaussianPlusResidueExtension_eq_original_complex hzPlus]
  simp only [gaussianPlusResidueExtension_at_pole, vsub_eq_sub, sub_zero, smul_eq_mul]
  have hzp : z - polePlus x ≠ 0 := sub_ne_zero.mpr hzPlus
  have hq : plusDenominatorQuotient x z ≠ 0 := by
    rw [plusDenominatorQuotient]
    exact div_ne_zero hden hzp
  simp only [plusDenominatorQuotient]
  field_simp [hzp, hden]

private theorem minus_slope_eq_raw_sub_principal {x t : ℝ} {z : ℂ}
    (hzPlus : z ≠ polePlus x) (hzMinus : z ≠ poleMinus x)
    (hden : denominator x z ≠ 0) :
    dslope (gaussianMinusResidueExtension x t) (poleMinus x) z =
      gaussianContourNumerator t z / denominator x z -
        gaussianMinusResidueValue x t / (z - poleMinus x) := by
  rw [dslope_of_ne _ hzMinus, slope]
  rw [gaussianMinusResidueExtension_eq_original_complex hzMinus]
  simp only [gaussianMinusResidueExtension_at_pole, vsub_eq_sub, sub_zero, smul_eq_mul]
  have hzm : z - poleMinus x ≠ 0 := sub_ne_zero.mpr hzMinus
  have hq : minusDenominatorQuotient x z ≠ 0 := by
    rw [minusDenominatorQuotient]
    exact div_ne_zero hden hzm
  simp only [minusDenominatorQuotient]
  field_simp [hzm, hden]

private def gaussianRegularizedKernelBasePlus (x t : ℝ) (z : ℂ) : ℂ :=
  dslope (gaussianPlusResidueExtension x t) (polePlus x) z -
    gaussianMinusResidueValue x t / (z - poleMinus x)

private def gaussianRegularizedKernelBaseMinus (x t : ℝ) (z : ℂ) : ℂ :=
  dslope (gaussianMinusResidueExtension x t) (poleMinus x) z -
    gaussianPlusResidueValue x t / (z - polePlus x)

def gaussianRegularizedKernelExtension (x t : ℝ) (z : ℂ) : ℂ :=
  Function.update
    (Function.update (gaussianRegularizedKernelBasePlus x t)
      (polePlus x)
      (gaussianRegularizedKernelBasePlus x t (polePlus x)))
    (poleMinus x)
    (gaussianRegularizedKernelBaseMinus x t (poleMinus x)) z

@[simp] theorem gaussianRegularizedKernelExtension_at_plus {x t : ℝ} (hx : x ≠ 0) :
    gaussianRegularizedKernelExtension x t (polePlus x) =
      gaussianRegularizedKernelBasePlus x t (polePlus x) := by
  rw [gaussianRegularizedKernelExtension, Function.update_of_ne (polePlus_ne_poleMinus hx),
    Function.update_self]

@[simp] theorem gaussianRegularizedKernelExtension_at_minus {x t : ℝ} :
    gaussianRegularizedKernelExtension x t (poleMinus x) =
      gaussianRegularizedKernelBaseMinus x t (poleMinus x) := by
  rw [gaussianRegularizedKernelExtension, Function.update_self]

theorem gaussianRegularizedKernelExtension_eq_raw
    {x t : ℝ} {z : ℂ} (hzPlus : z ≠ polePlus x) (hzMinus : z ≠ poleMinus x)
    (hden : denominator x z ≠ 0) :
    gaussianRegularizedKernelExtension x t z =
      regularizedKernel (gaussianContourNumerator t) x
        (gaussianPlusResidueValue x t) (gaussianMinusResidueValue x t) z := by
  have hp := plus_slope_eq_raw_sub_principal (t := t) hzPlus hzMinus hden
  rw [gaussianRegularizedKernelExtension, Function.update_of_ne hzMinus,
    Function.update_of_ne hzPlus]
  simp only [gaussianRegularizedKernelBasePlus]
  rw [hp]
  rfl

private theorem analyticAt_basePlus {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianRegularizedKernelBasePlus x t) (polePlus x) := by
  unfold gaussianRegularizedKernelBasePlus
  rcases analyticAt_gaussianPlusResidueExtension hx ht with ⟨p, hp⟩
  have hA := hp.has_fpower_series_dslope_fslope.analyticAt
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - poleMinus x) (polePlus x) :=
    analyticAt_id.sub analyticAt_const
  have hne : polePlus x - poleMinus x ≠ 0 := sub_ne_zero.mpr (polePlus_ne_poleMinus hx)
  exact hA.sub ((analyticAt_const.div hsub hne))

private theorem analyticAt_baseMinus {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianRegularizedKernelBaseMinus x t) (poleMinus x) := by
  unfold gaussianRegularizedKernelBaseMinus
  rcases analyticAt_gaussianMinusResidueExtension hx ht with ⟨p, hp⟩
  have hA := hp.has_fpower_series_dslope_fslope.analyticAt
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - polePlus x) (poleMinus x) :=
    analyticAt_id.sub analyticAt_const
  have hne : poleMinus x - polePlus x ≠ 0 := sub_ne_zero.mpr (polePlus_ne_poleMinus hx).symm
  exact hA.sub ((analyticAt_const.div hsub hne))

theorem analyticAt_gaussianRegularizedKernelExtension_plus {x t : ℝ}
    (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianRegularizedKernelExtension x t) (polePlus x) := by
  have hbase := analyticAt_basePlus hx ht
  apply hbase.congr
  filter_upwards [eventually_ne_nhds (polePlus_ne_poleMinus hx)] with z hz
  by_cases hp : z = polePlus x
  · subst z
    simp [gaussianRegularizedKernelExtension, Function.update_of_ne
      (polePlus_ne_poleMinus hx)]
  · simp [gaussianRegularizedKernelExtension, hp, hz]

theorem analyticAt_gaussianRegularizedKernelExtension_minus {x t : ℝ}
    (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianRegularizedKernelExtension x t) (poleMinus x) := by
  have hbase := analyticAt_baseMinus hx ht
  apply hbase.congr
  have hdenSlope : dslope (denominator x) (poleMinus x) (poleMinus x) ≠ 0 := by
    rw [dslope_same, (hasDerivAt_denominator_poleMinus x).deriv,
      denominator_deriv_poleMinus]
    exact mul_ne_zero (by norm_num)
      (by exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hx)))
  have hdsAnalytic : AnalyticAt ℂ (dslope (denominator x) (poleMinus x)) (poleMinus x) := by
    obtain ⟨q, hq⟩ := (by
      unfold denominator
      fun_prop : AnalyticAt ℂ (denominator x) (poleMinus x))
    exact hq.has_fpower_series_dslope_fslope.analyticAt
  have hevent : ∀ᶠ w : ℂ in 𝓝 (poleMinus x),
      dslope (denominator x) (poleMinus x) w ≠ 0 :=
    hdsAnalytic.continuousAt.eventually (isOpen_ne.mem_nhds hdenSlope)
  filter_upwards [eventually_ne_nhds (polePlus_ne_poleMinus hx).symm, hevent] with z hz hzdenSlope
  by_cases hm : z = poleMinus x
  · subst z
    simp [gaussianRegularizedKernelExtension]
  · have hzPlus : z ≠ polePlus x := hz
    have hsub : z - poleMinus x ≠ 0 := sub_ne_zero.mpr hm
    have hfactor : denominator x z =
        (z - poleMinus x) * dslope (denominator x) (poleMinus x) z := by
      rw [dslope_denominator_eq_minus_quotient hm]
      simp only [minusDenominatorQuotient]
      field_simp
    have hden : denominator x z ≠ 0 := by
      rw [hfactor]
      exact mul_ne_zero hsub hzdenSlope
    have hpraw := plus_slope_eq_raw_sub_principal (t := t) hzPlus hm hden
    have hmraw := minus_slope_eq_raw_sub_principal (t := t) hzPlus hm hden
    have hbaseeq : gaussianRegularizedKernelBasePlus x t z =
        gaussianRegularizedKernelBaseMinus x t z := by
      unfold gaussianRegularizedKernelBasePlus gaussianRegularizedKernelBaseMinus
      rw [hpraw, hmraw]
      ring
    rw [gaussianRegularizedKernelExtension, Function.update_of_ne hm,
      Function.update_of_ne hz]
    simp only [hbaseeq]

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
