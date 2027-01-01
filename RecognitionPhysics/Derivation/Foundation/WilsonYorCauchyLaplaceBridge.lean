import RecognitionPhysics.Derivation.Foundation.WilsonYorHariyaKernelIdentity
import Mathlib.MeasureTheory.Integral.Prod

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyLaplaceBridge

open MeasureTheory Real Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorHariyaKernelIdentity
noncomputable section

def gaussianDensity (t b : ℝ) : ℝ :=
  exp (-(b ^ 2) / (2 * t)) / sqrt (2 * Real.pi * t)

def cauchyLaplaceIntegrand (r t : ℝ) (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussianDensity t p.1 * F p.1 * cosh p.1 *
    (cosh p.2 * cos (r * sinh p.2) /
      (cosh (2 * p.1) + cosh (2 * p.2)))

theorem integral_cauchyLaplace_exchange
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) {F : ℝ → ℝ}
    (hprod : Integrable (fun p : ℝ × ℝ => cauchyLaplaceIntegrand r t F p) (volume.prod volume)) :
    (2 / Real.pi) *
        (∫ x : ℝ, ∫ b : ℝ,
          gaussianDensity t b * F b * cosh b *
            (cosh x * cos (r * sinh x) /
              (cosh (2 * b) + cosh (2 * x)))) =
      ∫ b : ℝ, gaussianDensity t b * F b * exp (-r * cosh b) := by
  have hswap := integral_integral_swap
    (f := fun b x => cauchyLaplaceIntegrand r t F (b, x)) hprod
  have hpoint : ∀ b : ℝ,
      (∫ x : ℝ, cauchyLaplaceIntegrand r t F (b, x)) =
        (Real.pi / 2) * (gaussianDensity t b * F b * exp (-r * cosh b)) := by
    intro b
    change (∫ x : ℝ,
      gaussianDensity t b * F b * cosh b *
        (cosh x * cos (r * sinh x) /
          (cosh (2 * b) + cosh (2 * x)))) = _
    have hmain := hariya_cauchy_spatial_integral (b := b) (r := r) hr
    rw [integral_const_mul, hmain]
    field_simp [ne_of_gt (cosh_pos b)]
  have hswap' :
      (∫ x : ℝ, ∫ b : ℝ,
        gaussianDensity t b * F b * cosh b *
          (cosh x * cos (r * sinh x) /
            (cosh (2 * b) + cosh (2 * x)))) =
        (∫ b : ℝ, ∫ x : ℝ, cauchyLaplaceIntegrand r t F (b, x)) := by
    simpa [cauchyLaplaceIntegrand] using hswap.symm
  calc
    (2 / Real.pi) *
        (∫ x : ℝ, ∫ b : ℝ,
          gaussianDensity t b * F b * cosh b *
            (cosh x * cos (r * sinh x) /
              (cosh (2 * b) + cosh (2 * x)))) =
        (2 / Real.pi) *
          (∫ b : ℝ, ∫ x : ℝ, cauchyLaplaceIntegrand r t F (b, x)) := by
      rw [hswap']
    _ = (2 / Real.pi) *
          (∫ b : ℝ, (Real.pi / 2) *
            (gaussianDensity t b * F b * exp (-r * cosh b))) := by
      apply congrArg (fun z : ℝ => (2 / Real.pi) * z)
      apply integral_congr_ae
      filter_upwards [] with b
      exact hpoint b
    _ = ∫ b : ℝ, gaussianDensity t b * F b * exp (-r * cosh b) := by
      rw [integral_const_mul]
      congr 1
      field_simp [Real.pi_ne_zero]

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyLaplaceBridge
