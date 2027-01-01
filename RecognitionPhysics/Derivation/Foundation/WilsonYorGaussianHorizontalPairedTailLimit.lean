import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPairedTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPairedTailLimit

open Complex
open Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPair
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPairedTail
noncomputable section
open scoped Topology Interval

theorem tendsto_gaussianUpperPrincipalPart_pair_tail_integral {x t : ℝ} :
    Tendsto
      (fun R : ℝ =>
        ∫ y in (max 1 (2 * |x|))..R,
          gaussianUpperPrincipalPart x t y +
            gaussianUpperPrincipalPart x t (-y))
      atTop
      (𝓝 <| ∫ y in Ioi (max 1 (2 * |x|)),
        gaussianUpperPrincipalPart x t y +
          gaussianUpperPrincipalPart x t (-y)) := by
  exact intervalIntegral_tendsto_integral_Ioi
    (max 1 (2 * |x|))
    (integrableOn_gaussianUpperPrincipalPart_pair_tail (x := x) (t := t))
    tendsto_id

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPairedTailLimit
