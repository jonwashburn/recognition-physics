import RecognitionPhysics.Derivation.Foundation.WilsonFiniteProductReferenceDisintegration
import Mathlib.MeasureTheory.Integral.Prod

namespace RecognitionPhysics.Derivation.Foundation.WilsonPrecisionConditionalDisintegration

open MeasureTheory ProbabilityTheory
open WilsonTiltedReferenceLaw
open scoped BigOperators ENNReal
noncomputable section

def fullPrecisionWeight
    {Ωout Ωone : Type*}
    (a : Ωout → ℝ) (w : Ωout → Ωone → ℝ) : Ωout × Ωone → ℝ :=
  fun z => a z.1 * w z.1 z.2

def exteriorPrecisionWeight
    {Ωout Ωone : Type*} [MeasurableSpace Ωone]
    (μone : Measure Ωone) (a : Ωout → ℝ) (w : Ωout → Ωone → ℝ) : Ωout → ℝ :=
  fun u => a u * ∫ x, w u x ∂μone

def fullPrecisionReferenceTilt
    {Ωout Ωone : Type*} [MeasurableSpace Ωout] [MeasurableSpace Ωone]
    (μout : Measure Ωout) (μone : Measure Ωone)
    (a : Ωout → ℝ) (w : Ωout → Ωone → ℝ) : Measure (Ωout × Ωone) :=
  referenceTilt (μout.prod μone) (fullPrecisionWeight a w)

def exteriorPrecisionReferenceTilt
    {Ωout Ωone : Type*} [MeasurableSpace Ωout] [MeasurableSpace Ωone]
    (μout : Measure Ωout) (μone : Measure Ωone)
    (a : Ωout → ℝ) (w : Ωout → Ωone → ℝ) : Measure Ωout :=
  referenceTilt μout (exteriorPrecisionWeight μone a w)

private theorem integral_referenceTilt_of_weight
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → ℝ)
    (hw : Integrable w μ)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_norm : 0 < ∫ x, w x ∂μ)
    (f : Ω → ℝ) :
    (∫ x, f x ∂referenceTilt μ w) =
      ∫ x, f x * (w x / ∫ y, w y ∂μ) ∂μ := by
  have hwm : AEMeasurable w μ := hw.aemeasurable
  have hden : AEMeasurable
      (fun x => ENNReal.ofReal (w x / ∫ y, w y ∂μ)) μ :=
    (hwm.div_const _).ennreal_ofReal
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (w x / ∫ y, w y ∂μ) < ∞ := by
    filter_upwards [] with x
    simp
  rw [referenceTilt, integral_withDensity_eq_integral_toReal_smul₀ hden htop]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal]
  · simp only [smul_eq_mul]
    ring
  · exact (div_nonneg (hw_nonneg x) hw_norm.le)

theorem integral_fullPrecisionReferenceTilt_disintegrates
    {Ωout Ωone : Type*}
    [MeasurableSpace Ωout] [MeasurableSpace Ωone]
    (μout : Measure Ωout) (μone : Measure Ωone)
    [IsProbabilityMeasure μout] [IsProbabilityMeasure μone]
    (a : Ωout → ℝ) (w : Ωout → Ωone → ℝ)
    (f : Ωout × Ωone → ℝ)
    (ha_nonneg : ∀ u, 0 ≤ a u)
    (hw_nonneg : ∀ u x, 0 ≤ w u x)
    (hw_int : ∀ u, Integrable (w u) μone)
    (hw_norm_pos : ∀ u, 0 < ∫ x, w u x ∂μone)
    (houter_int : Integrable (exteriorPrecisionWeight μone a w) μout)
    (hfull_int : Integrable (fullPrecisionWeight a w) (μout.prod μone))
    (hf_int : Integrable
      (fun z => f z * fullPrecisionWeight a w z) (μout.prod μone))
    (hfull_norm_pos : 0 < ∫ z, fullPrecisionWeight a w z ∂(μout.prod μone)) :
    (∫ z, f z ∂fullPrecisionReferenceTilt μout μone a w) =
      ∫ u, (∫ x, f (u, x) ∂referenceTilt μone (w u))
        ∂exteriorPrecisionReferenceTilt μout μone a w := by
  have hfull_nonneg : ∀ z, 0 ≤ fullPrecisionWeight a w z := by
    intro z
    exact mul_nonneg (ha_nonneg z.1) (hw_nonneg z.1 z.2)
  have houter_nonneg : ∀ u, 0 ≤ exteriorPrecisionWeight μone a w u := by
    intro u
    exact mul_nonneg (ha_nonneg u)
      (integral_nonneg (fun x => hw_nonneg u x))
  have hfull_den_eq :
      (∫ z, fullPrecisionWeight a w z ∂(μout.prod μone)) =
        ∫ u, exteriorPrecisionWeight μone a w u ∂μout := by
    calc
      (∫ z, fullPrecisionWeight a w z ∂(μout.prod μone)) =
          ∫ u, ∫ x, fullPrecisionWeight a w (u, x) ∂μone ∂μout :=
        MeasureTheory.integral_prod _ hfull_int
      _ = ∫ u, exteriorPrecisionWeight μone a w u ∂μout := by
        apply integral_congr_ae
        filter_upwards [] with u
        dsimp [fullPrecisionWeight, exteriorPrecisionWeight]
        rw [integral_const_mul]
  have houter_norm_pos :
      0 < ∫ u, exteriorPrecisionWeight μone a w u ∂μout := by
    rw [← hfull_den_eq]
    exact hfull_norm_pos
  have hfull_formula := integral_referenceTilt_of_weight
    (μout.prod μone) (fullPrecisionWeight a w) hfull_int hfull_nonneg
    hfull_norm_pos f
  have houter_formula := integral_referenceTilt_of_weight
    μout (exteriorPrecisionWeight μone a w) houter_int houter_nonneg
    houter_norm_pos
    (fun u => ∫ x, f (u, x) ∂referenceTilt μone (w u))
  have hinner_formula : ∀ u,
      (∫ x, f (u, x) ∂referenceTilt μone (w u)) =
        ∫ x, f (u, x) * (w u x / ∫ y, w u y ∂μone) ∂μone := by
    intro u
    exact integral_referenceTilt_of_weight μone (w u) (hw_int u)
      (hw_nonneg u) (hw_norm_pos u) (fun x => f (u, x))
  have hscaled_int : Integrable
      (fun z => f z * (fullPrecisionWeight a w z /
        ∫ y, fullPrecisionWeight a w y ∂(μout.prod μone)))
      (μout.prod μone) := by
    have hconst := hf_int.const_mul
      (∫ y, fullPrecisionWeight a w y ∂(μout.prod μone))⁻¹
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hconst
  have hprod_formula :
      (∫ z, f z * (fullPrecisionWeight a w z /
        ∫ y, fullPrecisionWeight a w y ∂(μout.prod μone))
        ∂(μout.prod μone)) =
      ∫ u, ∫ x, f (u, x) * (fullPrecisionWeight a w (u, x) /
        ∫ y, fullPrecisionWeight a w y ∂(μout.prod μone)) ∂μone ∂μout := by
    exact MeasureTheory.integral_prod _ hscaled_int
  change
    (∫ z, f z ∂referenceTilt (μout.prod μone) (fullPrecisionWeight a w)) =
      ∫ u, (∫ x, f (u, x) ∂referenceTilt μone (w u))
        ∂referenceTilt μout (exteriorPrecisionWeight μone a w)
  rw [hfull_formula, houter_formula]
  rw [← hfull_den_eq]
  rw [hprod_formula]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [hinner_formula u]
  dsimp [fullPrecisionWeight, exteriorPrecisionWeight]
  have hfactor :
      (∫ x, f (u, x) * (w u x / ∫ y, w u y ∂μone) ∂μone) *
          (a u * (∫ a_1, w u a_1 ∂μone) /
            ∫ z, a z.1 * w z.1 z.2 ∂(μout.prod μone)) =
        (a u * (∫ a_1, w u a_1 ∂μone) /
            ∫ z, a z.1 * w z.1 z.2 ∂(μout.prod μone)) *
          (∫ x, f (u, x) * (w u x / ∫ y, w u y ∂μone) ∂μone) := by
    ring
  rw [hfactor]
  calc
    _ = ∫ x,
        (a u * (∫ a_1, w u a_1 ∂μone) /
          ∫ z, a z.1 * w z.1 z.2 ∂(μout.prod μone)) *
          (f (u, x) * (w u x / ∫ y, w u y ∂μone)) ∂μone := by
      apply integral_congr_ae
      filter_upwards [] with x
      field_simp [ne_of_gt (hw_norm_pos u), ne_of_gt hfull_norm_pos]
    _ = _ := by rw [integral_const_mul]

end
end RecognitionPhysics.Derivation.Foundation.WilsonPrecisionConditionalDisintegration
