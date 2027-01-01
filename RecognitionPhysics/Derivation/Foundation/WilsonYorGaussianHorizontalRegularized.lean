import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalShift

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalRegularized

open Complex
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalShift
open scoped Topology
noncomputable section

private def upperShift (y : ℝ) : ℂ :=
  (y : ℂ) + (Real.pi / 2 : ℂ) * I

theorem regularizedKernel_upperShift_formula
    {x t y : ℝ}
    (hden : (Real.cosh (2 * x) : ℂ) - (Real.cosh (2 * y) : ℂ) ≠ 0)
    (hyPlus : (y : ℂ) ≠ (x : ℂ))
    (hyMinus : (y : ℂ) ≠ (-x : ℂ)) :
    regularizedKernel (gaussianContourNumerator t) x
        (gaussianPlusResidueValue x t) (gaussianMinusResidueValue x t)
        (upperShift y) =
      (-(Real.sinh y * Real.cosh y : ℝ) : ℂ) *
          Complex.exp (-((upperShift y) ^ 2) / (2 * (t : ℂ))) /
        ((Real.cosh (2 * x) : ℂ) - (Real.cosh (2 * y) : ℂ)) -
      gaussianPlusResidueValue x t / (y - x : ℂ) -
      gaussianMinusResidueValue x t / (y + x : ℂ) := by
  change regularizedKernel (gaussianContourNumerator t) x
      (gaussianPlusResidueValue x t) (gaussianMinusResidueValue x t)
      ((y : ℂ) + (Real.pi / 2 : ℂ) * I) = _
  have hnum : gaussianContourNumerator t
      ((y : ℂ) + (Real.pi / 2 : ℂ) * I) =
      (-(Real.sinh y * Real.cosh y : ℝ) : ℂ) *
        Complex.exp (-(((y : ℂ) + (Real.pi / 2 : ℂ) * I) ^ 2) /
          (2 * (t : ℂ))) := by
    simpa [upperShift] using (gaussianContourNumerator_upperShift t y)
  have hden' : denominator x
      ((y : ℂ) + (Real.pi / 2 : ℂ) * I) =
      (Real.cosh (2 * x) - Real.cosh (2 * y) : ℂ) := by
    simpa [upperShift] using (denominator_upperShift x y)
  have hp : ((y : ℂ) + (Real.pi / 2 : ℂ) * I) - polePlus x =
      (y - x : ℂ) := by
    simpa [upperShift] using (upperShift_sub_polePlus x y)
  have hm : ((y : ℂ) + (Real.pi / 2 : ℂ) * I) - poleMinus x =
      (y + x : ℂ) := by
    simpa [upperShift] using (upperShift_sub_poleMinus x y)
  unfold regularizedKernel
  rw [hnum, hden', hp, hm]
  exact rfl

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalRegularized
