import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianAnalyticRemovable

open Complex
open Filter
open scoped Topology
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable

private theorem denominator_analyticAt (x : ℝ) (z : ℂ) :
    AnalyticAt ℂ (denominator x) z := by
  unfold denominator
  fun_prop

private theorem gaussianNumerator_analyticAt (t : ℝ) (ht : 0 < t) (z : ℂ) :
    AnalyticAt ℂ (gaussianContourNumerator t) z := by
  have htc : (2 * (t : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num) (ne_of_gt ht))
  unfold gaussianContourNumerator
  fun_prop (disch := aesop)

private theorem dslope_denominator_analyticAt {x : ℝ} {p : ℂ} :
    AnalyticAt ℂ (dslope (denominator x) p) p := by
  obtain ⟨q, hq⟩ := denominator_analyticAt x p
  exact hq.has_fpower_series_dslope_fslope.analyticAt

private theorem dslope_denominator_at_plus {x : ℝ} :
    dslope (denominator x) (polePlus x) (polePlus x) =
      2 * Complex.sinh (2 * polePlus x) := by
  rw [dslope_same]
  exact (hasDerivAt_denominator_polePlus x).deriv

private theorem dslope_denominator_at_minus {x : ℝ} :
    dslope (denominator x) (poleMinus x) (poleMinus x) =
      2 * Complex.sinh (2 * poleMinus x) := by
  rw [dslope_same]
  exact (hasDerivAt_denominator_poleMinus x).deriv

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

theorem gaussianPlusResidueExtension_eq_original_complex {x t : ℝ} {z : ℂ}
    (hz : z ≠ polePlus x) :
    gaussianPlusResidueExtension x t z = gaussianContourNumerator t z /
      plusDenominatorQuotient x z := by
  simp [gaussianPlusResidueExtension, hz]

theorem gaussianMinusResidueExtension_eq_original_complex {x t : ℝ} {z : ℂ}
    (hz : z ≠ poleMinus x) :
    gaussianMinusResidueExtension x t z = gaussianContourNumerator t z /
      minusDenominatorQuotient x z := by
  simp [gaussianMinusResidueExtension, hz]

def gaussianPlusAnalyticExtension (x t : ℝ) (z : ℂ) : ℂ :=
  gaussianContourNumerator t z /
    dslope (denominator x) (polePlus x) z

def gaussianMinusAnalyticExtension (x t : ℝ) (z : ℂ) : ℂ :=
  gaussianContourNumerator t z /
    dslope (denominator x) (poleMinus x) z

private theorem dslope_denominator_plus_ne_zero {x : ℝ} (hx : x ≠ 0) :
    dslope (denominator x) (polePlus x) (polePlus x) ≠ 0 := by
  rw [dslope_denominator_at_plus, denominator_deriv_polePlus]
  exact mul_ne_zero (by norm_num)
    (by exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hx)))

private theorem dslope_denominator_minus_ne_zero {x : ℝ} (hx : x ≠ 0) :
    dslope (denominator x) (poleMinus x) (poleMinus x) ≠ 0 := by
  rw [dslope_denominator_at_minus, denominator_deriv_poleMinus]
  exact mul_ne_zero (by norm_num)
    (by exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hx)))

private theorem analyticPlusExtension_at_pole {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianPlusAnalyticExtension x t) (polePlus x) := by
  unfold gaussianPlusAnalyticExtension
  exact (gaussianNumerator_analyticAt t ht _).div
    (dslope_denominator_analyticAt (x := x) (p := polePlus x))
    (dslope_denominator_plus_ne_zero hx)

private theorem analyticMinusExtension_at_pole {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianMinusAnalyticExtension x t) (poleMinus x) := by
  unfold gaussianMinusAnalyticExtension
  exact (gaussianNumerator_analyticAt t ht _).div
    (dslope_denominator_analyticAt (x := x) (p := poleMinus x))
    (dslope_denominator_minus_ne_zero hx)

private theorem gaussianPlusResidueExtension_eq_analytic {x t : ℝ} (hx : x ≠ 0)
    (ht : 0 < t) :
    gaussianPlusResidueExtension x t = gaussianPlusAnalyticExtension x t := by
  funext z
  by_cases hz : z = polePlus x
  · subst z
    have hA := (analyticPlusExtension_at_pole hx ht).continuousAt.tendsto
    have hA' : Tendsto (gaussianPlusAnalyticExtension x t) (𝓝[≠] (polePlus x))
        (𝓝 (gaussianPlusAnalyticExtension x t (polePlus x))) :=
      hA.mono_left nhdsWithin_le_nhds
    have hEq : (fun w : ℂ => gaussianPlusAnalyticExtension x t w) =ᶠ[𝓝[≠] (polePlus x)]
        (fun w => gaussianContourNumerator t w / plusDenominatorQuotient x w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ polePlus x := by simpa using hw
      simp only [gaussianPlusAnalyticExtension]
      rw [dslope_denominator_eq_plus_quotient hw']
    have hA'' := hA'.congr' hEq
    have hR := tendsto_gaussian_plus_residue hx ht
    have hval : gaussianPlusAnalyticExtension x t (polePlus x) =
        gaussianPlusResidueValue x t := by
      exact tendsto_nhds_unique hA'' hR
    simp only [gaussianPlusResidueExtension_at_pole, hval]
  · rw [gaussianPlusResidueExtension_eq_original_complex hz]
    simp only [gaussianPlusAnalyticExtension, dslope_denominator_eq_plus_quotient hz]

private theorem gaussianMinusResidueExtension_eq_analytic {x t : ℝ} (hx : x ≠ 0)
    (ht : 0 < t) :
    gaussianMinusResidueExtension x t = gaussianMinusAnalyticExtension x t := by
  funext z
  by_cases hz : z = poleMinus x
  · subst z
    have hA := (analyticMinusExtension_at_pole hx ht).continuousAt.tendsto
    have hA' : Tendsto (gaussianMinusAnalyticExtension x t) (𝓝[≠] (poleMinus x))
        (𝓝 (gaussianMinusAnalyticExtension x t (poleMinus x))) :=
      hA.mono_left nhdsWithin_le_nhds
    have hEq : (fun w : ℂ => gaussianMinusAnalyticExtension x t w) =ᶠ[𝓝[≠] (poleMinus x)]
        (fun w => gaussianContourNumerator t w / minusDenominatorQuotient x w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ poleMinus x := by simpa using hw
      simp only [gaussianMinusAnalyticExtension]
      rw [dslope_denominator_eq_minus_quotient hw']
    have hA'' := hA'.congr' hEq
    have hR := tendsto_gaussian_minus_residue hx ht
    have hval : gaussianMinusAnalyticExtension x t (poleMinus x) =
        gaussianMinusResidueValue x t := by
      exact tendsto_nhds_unique hA'' hR
    simp only [gaussianMinusResidueExtension_at_pole, hval]
  · rw [gaussianMinusResidueExtension_eq_original_complex hz]
    simp only [gaussianMinusAnalyticExtension, dslope_denominator_eq_minus_quotient hz]

theorem analyticAt_gaussianPlusResidueExtension {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianPlusResidueExtension x t) (polePlus x) := by
  rw [gaussianPlusResidueExtension_eq_analytic hx ht]
  exact analyticPlusExtension_at_pole hx ht

theorem analyticAt_gaussianMinusResidueExtension {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    AnalyticAt ℂ (gaussianMinusResidueExtension x t) (poleMinus x) := by
  rw [gaussianMinusResidueExtension_eq_analytic hx ht]
  exact analyticMinusExtension_at_pole hx ht

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianAnalyticRemovable
