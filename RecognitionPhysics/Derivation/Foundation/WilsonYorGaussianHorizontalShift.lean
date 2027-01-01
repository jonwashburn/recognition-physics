import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedVerticalTail

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalShift

open Complex
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open scoped Topology
noncomputable section

private def upperShift (y : ℝ) : ℂ :=
  (y : ℂ) + (Real.pi / 2 : ℂ) * I

private def lowerShift (y : ℝ) : ℂ :=
  (y : ℂ) - (Real.pi / 2 : ℂ) * I

theorem denominator_upperShift (x y : ℝ) :
    denominator x (upperShift y) =
      (Real.cosh (2 * x) - Real.cosh (2 * y) : ℂ) := by
  unfold upperShift denominator
  have harg : (2 : ℂ) * ((y : ℂ) + (Real.pi / 2 : ℂ) * I) =
      (2 * y : ℂ) + (Real.pi : ℂ) * I := by
    push_cast
    ring
  rw [harg, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  norm_num [Real.sin_pi, Real.cos_pi, Complex.ofReal_cosh]
  ring

theorem denominator_lowerShift (x y : ℝ) :
    denominator x (lowerShift y) =
      (Real.cosh (2 * x) - Real.cosh (2 * y) : ℂ) := by
  unfold lowerShift denominator
  have harg : (2 : ℂ) * ((y : ℂ) - (Real.pi / 2 : ℂ) * I) =
      (2 * y : ℂ) - (Real.pi : ℂ) * I := by
    push_cast
    ring
  rw [harg, Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I]
  norm_num [Real.sin_pi, Real.cos_pi, Complex.ofReal_cosh]
  ring

theorem gaussianContourNumerator_upperShift (t y : ℝ) :
    gaussianContourNumerator t (upperShift y) =
      (-(Real.sinh y * Real.cosh y : ℝ) : ℂ) *
        Complex.exp (-((upperShift y) ^ 2) / (2 * (t : ℂ))) := by
  unfold upperShift gaussianContourNumerator
  rw [Complex.sinh_add, Complex.cosh_add, Complex.sinh_mul_I,
    Complex.cosh_mul_I]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two,
    Complex.ofReal_sinh, Complex.ofReal_cosh]
  ring_nf <;> norm_num [I_sq] <;> ring

theorem gaussianContourNumerator_lowerShift (t y : ℝ) :
    gaussianContourNumerator t (lowerShift y) =
      (-(Real.sinh y * Real.cosh y : ℝ) : ℂ) *
        Complex.exp (-((lowerShift y) ^ 2) / (2 * (t : ℂ))) := by
  unfold lowerShift gaussianContourNumerator
  rw [Complex.sinh_sub, Complex.cosh_sub, Complex.sinh_mul_I,
    Complex.cosh_mul_I]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two,
    Complex.ofReal_sinh, Complex.ofReal_cosh]
  ring_nf <;> norm_num [I_sq] <;> ring

theorem upperShift_sub_polePlus (x y : ℝ) :
    upperShift y - polePlus x = (y - x : ℂ) := by
  unfold upperShift polePlus
  push_cast
  ring

theorem upperShift_sub_poleMinus (x y : ℝ) :
    upperShift y - poleMinus x = (y + x : ℂ) := by
  unfold upperShift poleMinus
  push_cast
  ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalShift
