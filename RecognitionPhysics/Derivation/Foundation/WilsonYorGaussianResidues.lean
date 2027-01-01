import RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues

open Complex
open Filter
open scoped Topology
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue

def gaussianContourNumerator (t : ℝ) (z : ℂ) : ℂ :=
  Complex.sinh z * Complex.cosh z *
    Complex.exp (-(z ^ 2) / (2 * (t : ℂ)))

private theorem gaussianNumerator_differentiableAt {t : ℝ} (ht : 0 < t)
    (z : ℂ) : DifferentiableAt ℂ (gaussianContourNumerator t) z := by
  unfold gaussianContourNumerator
  fun_prop (disch := aesop)

private theorem sinh_cosh_polePlus (x : ℝ) :
    Complex.sinh (polePlus x) * Complex.cosh (polePlus x) =
      -(Real.sinh (2 * x) : ℂ) / 2 := by
  have htwo : Complex.sinh (2 * polePlus x) =
      -(Real.sinh (2 * x) : ℂ) := by
    have h := denominator_deriv_polePlus x
    linear_combination h / 2
  have hprod : Complex.sinh (polePlus x) * Complex.cosh (polePlus x) =
      Complex.sinh (2 * polePlus x) / 2 := by
    rw [Complex.sinh_two_mul]
    ring
  rw [hprod, htwo]

private theorem sinh_cosh_poleMinus (x : ℝ) :
    Complex.sinh (poleMinus x) * Complex.cosh (poleMinus x) =
      (Real.sinh (2 * x) : ℂ) / 2 := by
  have htwo : Complex.sinh (2 * poleMinus x) =
      (Real.sinh (2 * x) : ℂ) := by
    have h := denominator_deriv_poleMinus x
    linear_combination h / 2
  have hprod : Complex.sinh (poleMinus x) * Complex.cosh (poleMinus x) =
      Complex.sinh (2 * poleMinus x) / 2 := by
    rw [Complex.sinh_two_mul]
    ring
  rw [hprod, htwo]

theorem tendsto_gaussian_plus_residue {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    Tendsto (fun z : ℂ => gaussianContourNumerator t z /
      plusDenominatorQuotient x z) (𝓝[≠] (polePlus x))
      (𝓝 ((1 / 4 : ℂ) *
        Complex.exp (-((polePlus x) ^ 2) / (2 * (t : ℂ))))) := by
  have h := tendsto_plus_regularized_residue hx
    (N := gaussianContourNumerator t) (gaussianNumerator_differentiableAt ht _)
  convert h using 1
  congr 1
  have hs := sinh_cosh_polePlus x
  simp only [gaussianContourNumerator]
  rw [hs]
  have hsne : (Real.sinh (x * 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero hx (by norm_num)))
  have hsne2 : (Real.sinh (2 * x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hx))
  field_simp [hsne2]
  ring

theorem tendsto_gaussian_minus_residue {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    Tendsto (fun z : ℂ => gaussianContourNumerator t z /
      minusDenominatorQuotient x z) (𝓝[≠] (poleMinus x))
      (𝓝 ((1 / 4 : ℂ) *
        Complex.exp (-((poleMinus x) ^ 2) / (2 * (t : ℂ))))) := by
  have h := tendsto_minus_regularized_residue hx
    (N := gaussianContourNumerator t) (gaussianNumerator_differentiableAt ht _)
  convert h using 1
  congr 1
  have hs := sinh_cosh_poleMinus x
  simp only [gaussianContourNumerator]
  rw [hs]
  have hsne : (Real.sinh (x * 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero hx (by norm_num)))
  have hsne2 : (Real.sinh (2 * x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hx))
  field_simp [hsne2]
  ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
