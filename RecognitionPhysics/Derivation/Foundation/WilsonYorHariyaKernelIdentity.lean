import RecognitionPhysics.Derivation.Foundation.WilsonYorCauchySpatial

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorHariyaKernelIdentity

open MeasureTheory Real
open RecognitionPhysics.Derivation.Foundation.WilsonYorCauchySpatial
noncomputable section

theorem hariya_cauchy_spatial_integral {b r : ℝ} (hr : 0 ≤ r) :
    (∫ x : ℝ, cosh x * cos (r * sinh x) /
      (cosh (2 * b) + cosh (2 * x))) =
      Real.pi / (2 * cosh b) * Real.exp (-r * cosh b) := by
  have hden (x : ℝ) : cosh (2 * b) + cosh (2 * x) =
      2 * (cosh b ^ 2 + sinh x ^ 2) := by
    rw [Real.cosh_two_mul, Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.cosh_sq_sub_sinh_sq x]
  have hmain := cauchy_spatial_integral (b := b) (r := r) hr
  have hrewrite : (fun x : ℝ => cosh x * cos (r * sinh x) /
      (cosh (2 * b) + cosh (2 * x))) =
      (fun x : ℝ => (1 / 2 : ℝ) *
        (cosh x * cos (r * sinh x) /
          (cosh b ^ 2 + sinh x ^ 2))) := by
    funext x
    rw [hden]
    field_simp
  rw [hrewrite, integral_const_mul]
  convert congrArg (fun z : ℝ => (1 / 2 : ℝ) * z) hmain using 1 <;>
    ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorHariyaKernelIdentity
