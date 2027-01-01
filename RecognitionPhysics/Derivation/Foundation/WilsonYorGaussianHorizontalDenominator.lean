import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalRegularized

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalDenominator

open Real
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalShift
noncomputable section

theorem cosh_two_sub_cosh_two_factorization (x y : ℝ) :
    Real.cosh (2 * x) - Real.cosh (2 * y) =
      2 * Real.sinh (x + y) * Real.sinh (x - y) := by
  rw [Real.cosh_two_mul, Real.cosh_two_mul, Real.sinh_add, Real.sinh_sub]
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_sq_sub_sinh_sq y]

theorem horizontal_denominator_ne_zero_of_ne
    {x y : ℝ} (hyPlus : y ≠ x) (hyMinus : y ≠ -x) :
    (Real.cosh (2 * x) : ℂ) - (Real.cosh (2 * y) : ℂ) ≠ 0 := by
  have hxy : x + y ≠ 0 := by
    intro h
    apply hyMinus
    linarith
  have hmy : x - y ≠ 0 := sub_ne_zero.mpr hyPlus.symm
  have hsplus : Real.sinh (x + y) ≠ 0 :=
    Real.sinh_ne_zero.mpr hxy
  have hsminus : Real.sinh (x - y) ≠ 0 :=
    Real.sinh_ne_zero.mpr hmy
  have hreal : Real.cosh (2 * x) - Real.cosh (2 * y) ≠ 0 := by
    rw [cosh_two_sub_cosh_two_factorization]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsplus) hsminus
  exact_mod_cast hreal

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalDenominator
