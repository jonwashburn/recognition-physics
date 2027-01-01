import RecognitionPhysics.Derivation.Foundation.WilsonYorHariyaKernelIdentity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorRadialLaplace

open MeasureTheory Real Set
noncomputable section

theorem radial_exponential_kernel_integral {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-a * r) *
      (r * Real.exp (-c * r) / r)) = 1 / (a + c) := by
  have hrewrite : (fun r : ℝ => Real.exp (-a * r) *
      (r * Real.exp (-c * r) / r)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r : ℝ => Real.exp (-(a + c) * r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp [hr0]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae hrewrite]
  have hneg : -(a + c) < 0 := by linarith
  calc
    (∫ r in Ioi (0 : ℝ), Real.exp (-(a + c) * r)) =
        -Real.exp (-(a + c) * (0 : ℝ)) / (-(a + c)) :=
      integral_exp_mul_Ioi (a := -(a + c)) hneg (0 : ℝ)
    _ = 1 / (a + c) := by field_simp; simp

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorRadialLaplace
