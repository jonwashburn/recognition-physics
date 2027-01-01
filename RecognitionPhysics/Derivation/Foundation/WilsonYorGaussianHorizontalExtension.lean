import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRectangleAnalytic
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalRegularized
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalDenominator

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalExtension

open Complex
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalShift
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalRegularized
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalDenominator
noncomputable section

private def upperShift (y : ℝ) : ℂ :=
  (y : ℂ) + (Real.pi / 2 : ℂ) * I

theorem gaussianRegularizedKernelExtension_upperShift_formula
    {x t y : ℝ}
    (hden : (Real.cosh (2 * x) : ℂ) - (Real.cosh (2 * y) : ℂ) ≠ 0)
    (hyPlus : (y : ℂ) ≠ (x : ℂ))
    (hyMinus : (y : ℂ) ≠ (-x : ℂ)) :
    gaussianRegularizedKernelExtension x t (upperShift y) =
      (-(Real.sinh y * Real.cosh y : ℝ) : ℂ) *
          Complex.exp (-((upperShift y) ^ 2) / (2 * (t : ℂ))) /
        ((Real.cosh (2 * x) : ℂ) - (Real.cosh (2 * y) : ℂ)) -
      gaussianPlusResidueValue x t / (y - x : ℂ) -
      gaussianMinusResidueValue x t / (y + x : ℂ) := by
  have hzPlus : upperShift y ≠ polePlus x := by
    intro h
    have hr := congrArg Complex.re h
    have hyx : y = x := by
      simpa [upperShift, polePlus] using hr
    apply hyPlus
    exact_mod_cast hyx
  have hzMinus : upperShift y ≠ poleMinus x := by
    intro h
    have hr := congrArg Complex.re h
    have hyx : y = -x := by
      simpa [upperShift, poleMinus] using hr
    apply hyMinus
    exact_mod_cast hyx
  have hden' : denominator x (upperShift y) ≠ 0 := by
    have hident : denominator x (upperShift y) =
        (Real.cosh (2 * x) - Real.cosh (2 * y) : ℂ) := by
      simpa [upperShift] using (denominator_upperShift x y)
    rw [hident]
    exact hden
  rw [gaussianRegularizedKernelExtension_eq_raw hzPlus hzMinus hden']
  exact regularizedKernel_upperShift_formula hden hyPlus hyMinus

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalExtension
