import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles

open Complex
noncomputable section

def denominator (x : ℝ) (z : ℂ) : ℂ :=
  Complex.cosh (2 * z) + Complex.cosh (2 * (x : ℂ))

def polePlus (x : ℝ) : ℂ := (x : ℂ) + (Real.pi / 2 : ℂ) * I

def poleMinus (x : ℝ) : ℂ := -(x : ℂ) + (Real.pi / 2 : ℂ) * I

theorem denominator_factorization (x : ℝ) (z : ℂ) :
    denominator x z = 2 * Complex.cosh (z + (x : ℂ)) * Complex.cosh (z - (x : ℂ)) := by
  unfold denominator
  rw [Complex.cosh_two_mul, Complex.cosh_two_mul, Complex.cosh_add, Complex.cosh_sub]
  have hz := Complex.cosh_sq_sub_sinh_sq z
  have hx := Complex.cosh_sq_sub_sinh_sq (x : ℂ)
  have hz' : Complex.cosh z ^ 2 = Complex.sinh z ^ 2 + 1 := by linear_combination hz
  have hx' : Complex.cosh (x : ℂ) ^ 2 = Complex.sinh (x : ℂ) ^ 2 + 1 := by linear_combination hx
  calc
    Complex.cosh z ^ 2 + Complex.sinh z ^ 2 +
        (Complex.cosh (x : ℂ) ^ 2 + Complex.sinh (x : ℂ) ^ 2) =
        2 * (Complex.cosh z ^ 2 * Complex.cosh (x : ℂ) ^ 2 -
          Complex.sinh z ^ 2 * Complex.sinh (x : ℂ) ^ 2) := by
      rw [hz', hx']
      ring
    _ = 2 * (Complex.cosh z * Complex.cosh (x : ℂ) +
        Complex.sinh z * Complex.sinh (x : ℂ)) *
        (Complex.cosh z * Complex.cosh (x : ℂ) -
          Complex.sinh z * Complex.sinh (x : ℂ)) := by ring

private theorem cosh_pi_div_two_mul_I :
    Complex.cosh ((Real.pi / 2 : ℂ) * I) = 0 := by
  rw [Complex.cosh_mul_I]
  norm_num [Real.cos_pi_div_two]

theorem denominator_polePlus (x : ℝ) : denominator x (polePlus x) = 0 := by
  rw [denominator_factorization]
  unfold polePlus
  have h1 : (x : ℂ) + (Real.pi / 2 : ℂ) * I - (x : ℂ) =
      (Real.pi / 2 : ℂ) * I := by ring
  rw [h1, cosh_pi_div_two_mul_I]
  ring

theorem denominator_poleMinus (x : ℝ) : denominator x (poleMinus x) = 0 := by
  rw [denominator_factorization]
  unfold poleMinus
  have h1 : -(x : ℂ) + (Real.pi / 2 : ℂ) * I + (x : ℂ) =
      (Real.pi / 2 : ℂ) * I := by ring
  rw [h1, cosh_pi_div_two_mul_I]
  ring

theorem hasDerivAt_denominator_polePlus (x : ℝ) :
    HasDerivAt (denominator x) (2 * Complex.sinh (2 * polePlus x)) (polePlus x) := by
  unfold denominator
  have h := (Complex.hasDerivAt_cosh (2 * polePlus x)).comp (polePlus x)
    (hasDerivAt_const_mul (2 : ℂ))
  have h' := h.add_const (Complex.cosh (2 * (x : ℂ)))
  simpa [Function.comp_def, mul_comm] using h'

theorem hasDerivAt_denominator_poleMinus (x : ℝ) :
    HasDerivAt (denominator x) (2 * Complex.sinh (2 * poleMinus x)) (poleMinus x) := by
  unfold denominator
  have h := (Complex.hasDerivAt_cosh (2 * poleMinus x)).comp (poleMinus x)
    (hasDerivAt_const_mul (2 : ℂ))
  have h' := h.add_const (Complex.cosh (2 * (x : ℂ)))
  simpa [Function.comp_def, mul_comm] using h'

theorem denominator_deriv_polePlus (x : ℝ) :
    2 * Complex.sinh (2 * polePlus x) = -2 * (Real.sinh (2 * x) : ℂ) := by
  unfold polePlus
  have harg : (2 : ℂ) * ((x : ℂ) + (Real.pi / 2 : ℂ) * I) =
      (2 * x : ℂ) + (Real.pi : ℂ) * I := by ring
  rw [harg, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  norm_num [Real.sin_pi, Real.cos_pi]

theorem denominator_deriv_poleMinus (x : ℝ) :
    2 * Complex.sinh (2 * poleMinus x) = 2 * (Real.sinh (2 * x) : ℂ) := by
  unfold poleMinus
  have harg : (2 : ℂ) * (-(x : ℂ) + (Real.pi / 2 : ℂ) * I) =
      (-(2 * x) : ℂ) + (Real.pi : ℂ) * I := by ring
  rw [harg, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  norm_num [Real.sin_pi, Real.cos_pi, Real.sinh_neg, Complex.ofReal_sinh]

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
