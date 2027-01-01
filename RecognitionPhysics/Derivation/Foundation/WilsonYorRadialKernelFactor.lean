import RecognitionPhysics.Derivation.Foundation.WilsonYorRadialLaplace

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorRadialKernelFactor

open MeasureTheory Real Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorRadialLaplace
noncomputable section

theorem yor_radial_kernel_factor {a x : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-a * r) *
      (r * Real.exp (-r * Real.cosh x) / r)) =
      1 / (a + Real.cosh x) := by
  simpa [mul_comm] using
    (radial_exponential_kernel_integral ha (Real.cosh_pos x))

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorRadialKernelFactor
