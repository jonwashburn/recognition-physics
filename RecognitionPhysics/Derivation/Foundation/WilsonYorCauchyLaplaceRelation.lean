import RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyLaplaceBridge

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyLaplaceRelation

open MeasureTheory Real Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyLaplaceBridge
noncomputable section

theorem cauchy_relation_implies_laplace
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) {F G : ℝ → ℝ}
    (hprod : Integrable
      (fun p : ℝ × ℝ => cauchyLaplaceIntegrand r t F p) (volume.prod volume))
    (hG : Integrable
      (fun x : ℝ => gaussianDensity t x * G x * cosh x *
        cos (r * sinh x)))
    (hrel : ∀ x : ℝ,
      (2 / Real.pi) *
        (∫ b : ℝ, gaussianDensity t b * F b * cosh b /
          (cosh (2 * b) + cosh (2 * x))) =
        gaussianDensity t x * G x) :
    (∫ b : ℝ, gaussianDensity t b * F b * exp (-r * cosh b)) =
      ∫ x : ℝ, gaussianDensity t x * G x * cosh x *
        cos (r * sinh x) := by
  have hbridge := integral_cauchyLaplace_exchange hr ht hprod
  rw [← hbridge]
  have hrewrite :
      (∫ x : ℝ, ∫ b : ℝ,
        gaussianDensity t b * F b * cosh b *
          (cosh x * cos (r * sinh x) /
            (cosh (2 * b) + cosh (2 * x)))) =
      ∫ x : ℝ, cosh x * cos (r * sinh x) *
        (∫ b : ℝ, gaussianDensity t b * F b * cosh b /
          (cosh (2 * b) + cosh (2 * x))) := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with b
    ring
  rw [hrewrite]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hx := hrel x
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have hcancel : (2 / Real.pi : ℝ) *
      (Real.pi / 2) = 1 := by field_simp
  calc
    (2 / Real.pi) *
        (cosh x * cos (r * sinh x) *
          (∫ b : ℝ, gaussianDensity t b * F b * cosh b /
            (cosh (2 * b) + cosh (2 * x)))) =
        cosh x * cos (r * sinh x) *
          ((2 / Real.pi) *
            (∫ b : ℝ, gaussianDensity t b * F b * cosh b /
              (cosh (2 * b) + cosh (2 * x)))) := by ring
    _ = cosh x * cos (r * sinh x) * (gaussianDensity t x * G x) := by
      rw [hrel x]
    _ = gaussianDensity t x * G x * cosh x * cos (r * sinh x) := by ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyLaplaceRelation
