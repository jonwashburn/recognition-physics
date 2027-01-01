import RecognitionPhysics.Derivation.Foundation.WilsonYorDensityBound
import Mathlib.MeasureTheory.Group.Integral

namespace RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonGaussianIdentity

open MeasureTheory Real
noncomputable section

theorem gaussian_sine_zero_integral {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) *
      Real.sin (Real.pi * x / t)) = 0 := by
  let f : ℝ → ℝ := fun x =>
    Real.exp (-(x ^ 2) / (2 * t)) * Real.sin (Real.pi * x / t)
  have hn := integral_neg_eq_self f (volume : Measure ℝ)
  have he : (fun x : ℝ => f (-x)) = fun x => -f x := by
    funext x
    dsimp [f]
    simp only [mul_neg, neg_mul, neg_div, neg_neg, Real.sin_neg]
    congr 1
    ring
  rw [he, integral_neg] at hn
  change (∫ x : ℝ, f x) = 0
  linear_combination -(1 / 2 : ℝ) * hn

theorem yor_zero_stieltjes_cancellation {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) *
      Real.sin (Real.pi * x / t)) = 0 :=
  gaussian_sine_zero_integral ht

end
end RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonGaussianIdentity
