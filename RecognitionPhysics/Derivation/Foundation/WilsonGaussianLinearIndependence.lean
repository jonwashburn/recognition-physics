import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.CharacteristicFunction

namespace RecognitionPhysics.Derivation.Foundation.WilsonGaussianLinearIndependence
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ProbabilityTheory
noncomputable section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

theorem gaussian_linear_images_independent (μ : Measure E) [IsGaussian μ]
    (L : E →L[ℝ] F) (M : E →L[ℝ] G)
    (hcross : ∀ (u : StrongDual ℝ F) (v : StrongDual ℝ G),
      covarianceBilinDual μ (u.comp L) (v.comp M) = 0) :
    IndepFun L M μ := by
  apply (indepFun_iff_charFunDual_prod L.measurable.aemeasurable
    M.measurable.aemeasurable).mpr
  intro q
  change charFunDual (μ.map (L.prod M)) q =
    charFunDual (μ.map L) (q.comp (.inl ℝ F G)) *
      charFunDual (μ.map M) (q.comp (.inr ℝ F G))
  rw [charFunDual_map,charFunDual_map,charFunDual_map]
  let u : StrongDual ℝ E := (q.comp (.inl ℝ F G)).comp L
  let v : StrongDual ℝ E := (q.comp (.inr ℝ F G)).comp M
  have hq : q.comp (L.prod M) = u + v := by
    ext x
    change q (L x,M x) = q (L x,0) + q (0,M x)
    rw [← map_add]
    simp
  have huv : covarianceBilinDual μ u v = 0 := hcross _ _
  have hvu : covarianceBilinDual μ v u = 0 := by
    rw [covarianceBilinDual_comm]
    exact huv
  change charFunDual μ (q.comp (L.prod M)) = charFunDual μ u * charFunDual μ v
  rw [hq,IsGaussian.charFunDual_eq',IsGaussian.charFunDual_eq',
    IsGaussian.charFunDual_eq',← Complex.exp_add]
  congr 1
  simp only [map_add,ContinuousLinearMap.add_apply,huv,hvu,add_zero,zero_add]
  push_cast
  ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonGaussianLinearIndependence
