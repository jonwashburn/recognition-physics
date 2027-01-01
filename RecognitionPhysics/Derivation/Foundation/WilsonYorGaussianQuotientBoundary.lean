import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianDenominatorBound

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary

open Complex
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianBoundaryEnvelope
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianDenominatorBound
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles

theorem norm_gaussianContourQuotient_vertical_le {x R y t : ℝ}
    (ht : 0 < t) (hR : 0 ≤ R)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    ‖gaussianContourNumerator t ((R : ℂ) + (y : ℂ) * I) /
        denominator x ((R : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (2 * (|R| + |y|) + (-R ^ 2 + y ^ 2) / (2 * t)) /
        (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
  have hnum := norm_gaussianContourNumerator_vertical (R := R) (y := y) ht
  have hden := norm_denominator_vertical_lower (x := x) (R := R) (y := y) hR
  rw [norm_div]
  exact div_le_div₀ (Real.exp_nonneg _) hnum (sub_pos.mpr hgap) hden

theorem denominator_vertical_ne_zero {x R y : ℝ} (hR : 0 ≤ R)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    denominator x ((R : ℂ) + (y : ℂ) * I) ≠ 0 := by
  intro hz
  have hden := norm_denominator_vertical_lower (x := x) (R := R) (y := y) hR
  rw [hz, norm_zero] at hden
  linarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary
