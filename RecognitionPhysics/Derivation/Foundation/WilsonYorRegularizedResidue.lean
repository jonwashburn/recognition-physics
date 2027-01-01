import RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue

open Complex
open Filter
open scoped Topology
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles

def plusDenominatorQuotient (x : ℝ) (z : ℂ) : ℂ :=
  denominator x z / (z - polePlus x)

def minusDenominatorQuotient (x : ℝ) (z : ℂ) : ℂ :=
  denominator x z / (z - poleMinus x)

theorem tendsto_plusDenominatorQuotient (x : ℝ) :
    Tendsto (plusDenominatorQuotient x) (𝓝[≠] (polePlus x))
      (𝓝 (2 * Complex.sinh (2 * polePlus x))) := by
  have h := (hasDerivAt_denominator_polePlus x).tendsto_slope
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ polePlus x := by simpa using hz
  simp only [slope, plusDenominatorQuotient, denominator_polePlus, sub_zero,
    smul_eq_mul, vsub_eq_sub]
  field_simp [hz']

theorem tendsto_minusDenominatorQuotient (x : ℝ) :
    Tendsto (minusDenominatorQuotient x) (𝓝[≠] (poleMinus x))
      (𝓝 (2 * Complex.sinh (2 * poleMinus x))) := by
  have h := (hasDerivAt_denominator_poleMinus x).tendsto_slope
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ poleMinus x := by simpa using hz
  simp only [slope, minusDenominatorQuotient, denominator_poleMinus, sub_zero,
    smul_eq_mul, vsub_eq_sub]
  field_simp [hz']

private theorem plusDerivative_ne_zero {x : ℝ} (hx : x ≠ 0) :
    2 * Complex.sinh (2 * polePlus x) ≠ 0 := by
  rw [denominator_deriv_polePlus]
  exact mul_ne_zero (by norm_num) (by
    exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hx)))

private theorem minusDerivative_ne_zero {x : ℝ} (hx : x ≠ 0) :
    2 * Complex.sinh (2 * poleMinus x) ≠ 0 := by
  rw [denominator_deriv_poleMinus]
  exact mul_ne_zero (by norm_num) (by
    exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hx)))

theorem tendsto_plus_regularized_residue {x : ℝ} (hx : x ≠ 0)
    {N : ℂ → ℂ} (hN : DifferentiableAt ℂ N (polePlus x)) :
    Tendsto (fun z : ℂ => N z / plusDenominatorQuotient x z)
      (𝓝[≠] (polePlus x))
      (𝓝 (N (polePlus x) / (-2 * (Real.sinh (2 * x) : ℂ)))) := by
  have hnum : Tendsto N (𝓝[≠] (polePlus x)) (𝓝 (N (polePlus x))) :=
    hN.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden := tendsto_plusDenominatorQuotient x
  have hden' : Tendsto (plusDenominatorQuotient x) (𝓝[≠] (polePlus x))
      (𝓝 (-2 * (Real.sinh (2 * x) : ℂ))) := by
    simpa [denominator_deriv_polePlus] using hden
  have hne : (-2 * (Real.sinh (2 * x) : ℂ)) ≠ 0 := by
    simpa [denominator_deriv_polePlus] using plusDerivative_ne_zero hx
  have hquot := hnum.div hden' hne
  exact hquot

theorem tendsto_minus_regularized_residue {x : ℝ} (hx : x ≠ 0)
    {N : ℂ → ℂ} (hN : DifferentiableAt ℂ N (poleMinus x)) :
    Tendsto (fun z : ℂ => N z / minusDenominatorQuotient x z)
      (𝓝[≠] (poleMinus x))
      (𝓝 (N (poleMinus x) / (2 * (Real.sinh (2 * x) : ℂ)))) := by
  have hnum : Tendsto N (𝓝[≠] (poleMinus x)) (𝓝 (N (poleMinus x))) :=
    hN.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden := tendsto_minusDenominatorQuotient x
  have hden' : Tendsto (minusDenominatorQuotient x) (𝓝[≠] (poleMinus x))
      (𝓝 (2 * (Real.sinh (2 * x) : ℂ))) := by
    simpa [denominator_deriv_poleMinus] using hden
  have hne : (2 * (Real.sinh (2 * x) : ℂ)) ≠ 0 := by
    simpa [denominator_deriv_poleMinus] using minusDerivative_ne_zero hx
  have hquot := hnum.div hden' hne
  exact hquot

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue
