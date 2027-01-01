import RecognitionPhysics.Derivation.Foundation.WilsonPrecisionConditionalDisintegration

namespace RecognitionPhysics.Derivation.Foundation.WilsonGaussianPrecisionDisintegration

open MeasureTheory ProbabilityTheory
open WilsonTiltedReferenceLaw WilsonNativeConditionalDensity
open WilsonCompletionReferenceLaw WilsonPrecisionConditionalDisintegration
open WilsonSingleFaceDisintegration WilsonGaussianCompletion
open WilsonFourierCompletion
open scoped BigOperators ENNReal Topology
noncomputable section

variable {P E Ωout Ωone : Type*}
  [Fintype P] [Fintype E] [DecidableEq P]
  [MeasurableSpace Ωout] [MeasurableSpace Ωone]

def gaussianExteriorZero
    (A : P → E → ℤ) (tout : Ωout → P → ℝ) (u : Ωout) : ℝ :=
  (completion A (fun p k => gaussianCoeffComplex (tout u p) k) 0).re

def gaussianAdjoinedWeight
    (A : P → E → ℤ) (column : E → ℤ)
    (tout : Ωout → P → ℝ) (t : Ωone → ℝ)
    (z : Ωout × Ωone) : ℝ :=
  (completion (adjoinColumn A column)
    (adjoinCoefficients
      (fun p k => gaussianCoeffComplex (tout z.1 p) k)
      (fun n => gaussianCoeffComplex (t z.2) n)) 0).re

theorem gaussian_full_weight_eq_adjoined
    (A : P → E → ℤ) (column : E → ℤ)
    (tout : Ωout → P → ℝ) (t : Ωone → ℝ)
    (htout : ∀ u p, 0 < tout u p) (ht : ∀ x, 0 < t x)
    (u : Ωout) (x : Ωone) :
    fullPrecisionWeight
        (gaussianExteriorZero A tout)
        (fun u x => gaussianCompletionWeight A (tout u) column t x) (u, x) =
      gaussianAdjoinedWeight A column tout t (u, x) := by
  have hC0 : 0 < gaussianExteriorZero A tout u := by
    unfold gaussianExteriorZero
    exact lt_of_lt_of_le zero_lt_one
      (gaussian_completion_zero_re_ge_one A (tout u) (htout u))
  have hratio := gaussianCompletionWeight_eq_adjoined_div
    (A := A) (tout := tout u) (column := column) (t := t)
    (ht := ht) (htout := htout u) x
  have hC0' : 0 <
      (completion A (fun p k => gaussianCoeffComplex (tout u p) k) 0).re := by
    exact hC0
  unfold fullPrecisionWeight gaussianExteriorZero gaussianAdjoinedWeight
  dsimp
  rw [hratio]
  rw [← mul_div_assoc]
  apply (div_eq_iff (ne_of_gt hC0')).2
  ring

theorem gaussian_full_referenceTilt_eq_actual
    (μout : Measure Ωout) (μone : Measure Ωone)
    (A : P → E → ℤ) (column : E → ℤ)
    (tout : Ωout → P → ℝ) (t : Ωone → ℝ)
    (htout : ∀ u p, 0 < tout u p) (ht : ∀ x, 0 < t x) :
    fullPrecisionReferenceTilt μout μone
        (gaussianExteriorZero A tout)
        (fun u x => gaussianCompletionWeight A (tout u) column t x) =
      referenceTilt (μout.prod μone) (gaussianAdjoinedWeight A column tout t) := by
  unfold fullPrecisionReferenceTilt
  have hfun :
      fullPrecisionWeight
          (gaussianExteriorZero A tout)
          (fun u x => gaussianCompletionWeight A (tout u) column t x) =
        gaussianAdjoinedWeight A column tout t := by
    funext z
    exact gaussian_full_weight_eq_adjoined A column tout t htout ht z.1 z.2
  rw [hfun]

theorem gaussian_conditional_kernel_is_probability
    (μone : Measure Ωone) [IsProbabilityMeasure μone]
    (A : P → E → ℤ) (column : E → ℤ)
    (tout : Ωout → P → ℝ) (t : Ωone → ℝ)
    (htout : ∀ u p, 0 < tout u p) (ht : ∀ x, 0 < t x)
    (htm : Measurable t)
    (hθ : Integrable (gaussianThetaWeight t) μone)
    (hθ9 : (∫ x, gaussianThetaWeight t x ∂μone) ≤ 9) :
    ∀ u, IsProbabilityMeasure
      (referenceTilt μone (gaussianCompletionWeight A (tout u) column t)) := by
  intro u
  exact (gaussian_reference_law μone A (tout u) (htout u) column t ht htm hθ hθ9).1

theorem integral_gaussianAdjoinedReferenceTilt_disintegrates
    (μout : Measure Ωout) (μone : Measure Ωone)
    [IsProbabilityMeasure μout] [IsProbabilityMeasure μone]
    (A : P → E → ℤ) (column : E → ℤ)
    (tout : Ωout → P → ℝ) (t : Ωone → ℝ)
    (f : Ωout × Ωone → ℝ)
    (htout : ∀ u p, 0 < tout u p) (ht : ∀ x, 0 < t x)
    (htm : Measurable t)
    (hθ : Integrable (gaussianThetaWeight t) μone)
    (hθ9 : (∫ x, gaussianThetaWeight t x ∂μone) ≤ 9)
    (houter_int : Integrable
      (exteriorPrecisionWeight μone (gaussianExteriorZero A tout)
        (fun u x => gaussianCompletionWeight A (tout u) column t x)) μout)
    (hfull_int : Integrable
      (fullPrecisionWeight (gaussianExteriorZero A tout)
        (fun u x => gaussianCompletionWeight A (tout u) column t x))
      (μout.prod μone))
    (hf_int : Integrable
      (fun z => f z * fullPrecisionWeight (gaussianExteriorZero A tout)
        (fun u x => gaussianCompletionWeight A (tout u) column t x) z)
      (μout.prod μone))
    (hfull_norm_pos : 0 < ∫ z, fullPrecisionWeight (gaussianExteriorZero A tout)
        (fun u x => gaussianCompletionWeight A (tout u) column t x) z
        ∂(μout.prod μone)) :
    (∫ z, f z ∂referenceTilt (μout.prod μone)
      (gaussianAdjoinedWeight A column tout t)) =
      ∫ u, (∫ x, f (u, x) ∂referenceTilt μone
        (gaussianCompletionWeight A (tout u) column t))
        ∂exteriorPrecisionReferenceTilt μout μone
          (gaussianExteriorZero A tout)
          (fun u x => gaussianCompletionWeight A (tout u) column t x) := by
  have ha_nonneg : ∀ u, 0 ≤ gaussianExteriorZero A tout u := by
    intro u
    unfold gaussianExteriorZero
    exact le_trans zero_le_one
      (gaussian_completion_zero_re_ge_one A (tout u) (htout u))
  have hw_nonneg : ∀ u x,
      0 ≤ gaussianCompletionWeight A (tout u) column t x := by
    intro u x
    exact le_trans zero_le_one
      (gaussian_completion_weight_bounds A (tout u) (htout u) column t ht x).1
  have hw_int : ∀ u, Integrable
      (gaussianCompletionWeight A (tout u) column t) μone := by
    intro u
    have hm := gaussian_completion_weight_measurable A (tout u) (htout u)
      column t ht htm
    apply hθ.mono' hm.aestronglyMeasurable
    filter_upwards [] with x
    have hb := gaussian_completion_weight_bounds A (tout u) (htout u)
      column t ht x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg u x)] using hb.2
  have hw_norm_pos : ∀ u, 0 < ∫ x,
      gaussianCompletionWeight A (tout u) column t x ∂μone := by
    intro u
    have hm := gaussian_completion_weight_measurable A (tout u) (htout u)
      column t ht htm
    have hi := integral_mono (integrable_const (μ := μone) (1 : ℝ))
      (hw_int u) (fun x =>
        (gaussian_completion_weight_bounds A (tout u) (htout u) column t ht x).1)
    have hi' : (1 : ℝ) ≤ ∫ x,
        gaussianCompletionWeight A (tout u) column t x ∂μone := by
      simpa [integral_const] using hi
    exact lt_of_lt_of_le zero_lt_one hi'
  have hdis := integral_fullPrecisionReferenceTilt_disintegrates
    μout μone (gaussianExteriorZero A tout)
    (fun u x => gaussianCompletionWeight A (tout u) column t x) f
    ha_nonneg hw_nonneg hw_int hw_norm_pos houter_int hfull_int hf_int
    hfull_norm_pos
  rw [← gaussian_full_referenceTilt_eq_actual μout μone A column tout t htout ht]
  exact hdis

end
end RecognitionPhysics.Derivation.Foundation.WilsonGaussianPrecisionDisintegration
