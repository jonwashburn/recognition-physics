import RecognitionPhysics.Derivation.Foundation.WilsonCompressedClippingInstantiation
import RecognitionPhysics.Derivation.Foundation.WilsonPrecisionConditionalDisintegration

namespace RecognitionPhysics.Derivation.Foundation.WilsonCompressedClippingMoment

open scoped BigOperators InnerProductSpace
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision
open RecognitionPhysics.Derivation.Foundation.WilsonCompressedClippingInstantiation
open RecognitionPhysics.Derivation.Foundation.WilsonPrecisionConditionalDisintegration
open RecognitionPhysics.Derivation.Foundation.WilsonTiltedReferenceLaw
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev U := EuclideanSpace ℝ ι

def lowerClip (a : ℝ) (t : ι → ℝ) : ι → ℝ :=
  fun i => max (t i) a

theorem lowerClip_pos
    (a : ℝ) (t : ι → ℝ) (ha : 0 < a) :
    ∀ i, 0 < lowerClip a t i := by
  intro i
  exact lt_of_lt_of_le ha (le_max_right _ _)

theorem lowerClip_ge
    (a : ℝ) (t : ι → ℝ) :
    ∀ i, a ≤ lowerClip a t i := by
  intro i
  exact le_max_right _ _

theorem lowerClip_update_of_lt
    (a : ℝ) (t : ι → ℝ) (j : ι) (hj : t j < a) :
    Function.update (lowerClip a t) j a = lowerClip a t := by
  funext i
  by_cases hij : i = j
  · subst i
    simp [Function.update, lowerClip, max_eq_right (le_of_lt hj)]
  · simp [Function.update, hij]

theorem compressed_clipped_response_eq_forced
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a : ℝ)
    (H : E) (ha : 0 < a) (j : ι) (hj : t j < a) :
    inverse (compressedPrecision E (lowerClip a t))
        (compressedPrecision_strict_positive E (lowerClip a t)
          (lowerClip_pos a t ha)) H =
      inverse (compressedFacePrecision E (lowerClip a t) a j)
        (compressedFacePrecision_strict_positive E (lowerClip a t) a j
          (lowerClip_pos a t ha) ha (lowerClip_ge a t j)) H := by
  have hupdate := lowerClip_update_of_lt a t j hj
  have hprec := compressedPrecision_update_eq_compressedFace
    E (lowerClip a t) a j
  have hprec' : compressedPrecision E (lowerClip a t) =
      compressedFacePrecision E (lowerClip a t) a j := by
    rw [← hprec]
    exact congrArg (fun s => compressedPrecision E s) hupdate.symm
  have hright : compressedPrecision E (lowerClip a t)
      (inverse (compressedFacePrecision E (lowerClip a t) a j)
        (compressedFacePrecision_strict_positive E (lowerClip a t) a j
          (lowerClip_pos a t ha) ha (lowerClip_ge a t j)) H) = H := by
    rw [hprec']
    exact inverse_equation _ _ _
  exact (inverse_unique (compressedPrecision E (lowerClip a t))
    (compressedPrecision_strict_positive E (lowerClip a t)
      (lowerClip_pos a t ha)) H _ hright).symm

def lowInverseFactor (a : ℝ) {Ω : Type*} (t : Ω → ℝ) (x : Ω) : ℝ :=
  if t x < a then (t x)⁻¹ else 0

def lowInverseResponseTest
    {Ωout Ωone : Type*} (a : ℝ) (t : Ωone → ℝ)
    (F : Ωout → ℝ) (z : Ωout × Ωone) : ℝ :=
  lowInverseFactor a t z.2 * (F z.1) ^ 2

theorem integral_fullPrecision_lowInverse_response_le
    {Ωout Ωone : Type*}
    [MeasurableSpace Ωout] [MeasurableSpace Ωone]
    (μout : Measure Ωout) (μone : Measure Ωone)
    [IsProbabilityMeasure μout] [IsProbabilityMeasure μone]
    (aout : Ωout → ℝ) (w : Ωout → Ωone → ℝ)
    (threshold : ℝ) (t : Ωone → ℝ) (F : Ωout → ℝ) (q : ℝ)
    (haout : ∀ u, 0 ≤ aout u)
    (hw_nonneg : ∀ u x, 0 ≤ w u x)
    (hw_int : ∀ u, Integrable (w u) μone)
    (hw_norm_pos : ∀ u, 0 < ∫ x, w u x ∂μone)
    (houter_int : Integrable
      (exteriorPrecisionWeight μone aout w) μout)
    (hfull_int : Integrable
      (fullPrecisionWeight aout w) (μout.prod μone))
    (hfull_norm_pos : 0 < ∫ z, fullPrecisionWeight aout w z
      ∂(μout.prod μone))
    (hF_int : Integrable
      (fun u => (F u) ^ 2)
      (exteriorPrecisionReferenceTilt μout μone aout w))
    (hinner_int : Integrable
      (fun u => ∫ x, lowInverseFactor threshold t x * (F u) ^ 2
        ∂referenceTilt μone (w u))
      (exteriorPrecisionReferenceTilt μout μone aout w))
    (hmoment : ∀ u, (∫ x, lowInverseFactor threshold t x
      ∂referenceTilt μone (w u)) ≤ q)
    (hq : 0 ≤ q)
    (hf_int : Integrable
      (fun z => lowInverseResponseTest threshold t F z *
        fullPrecisionWeight aout w z) (μout.prod μone)) :
    (∫ z, lowInverseResponseTest threshold t F z
      ∂fullPrecisionReferenceTilt μout μone aout w) ≤
      q * (∫ u, (F u) ^ 2
        ∂exteriorPrecisionReferenceTilt μout μone aout w) := by
  let f : Ωout × Ωone → ℝ := lowInverseResponseTest threshold t F
  have hdis := integral_fullPrecisionReferenceTilt_disintegrates
    μout μone aout w f haout hw_nonneg hw_int hw_norm_pos
    houter_int hfull_int hf_int hfull_norm_pos
  have hinner_eq : ∀ u,
      (∫ x, f (u, x) ∂referenceTilt μone (w u)) =
        (F u) ^ 2 * (∫ x, lowInverseFactor threshold t x
          ∂referenceTilt μone (w u)) := by
    intro u
    calc
      (∫ x, f (u, x) ∂referenceTilt μone (w u)) =
          ∫ x, (F u) ^ 2 * lowInverseFactor threshold t x
            ∂referenceTilt μone (w u) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [f, lowInverseResponseTest]
        ring
      _ = (F u) ^ 2 * (∫ x, lowInverseFactor threshold t x
          ∂referenceTilt μone (w u)) := by
        rw [integral_const_mul]
  have hpoint : ∀ u,
      (∫ x, f (u, x) ∂referenceTilt μone (w u)) ≤
        q * (F u) ^ 2 := by
    intro u
    rw [hinner_eq u]
    calc
      (F u) ^ 2 * (∫ x, lowInverseFactor threshold t x
          ∂referenceTilt μone (w u)) ≤ (F u) ^ 2 * q :=
        mul_le_mul_of_nonneg_left (hmoment u) (sq_nonneg _)
      _ = q * (F u) ^ 2 := by ring
  have hupper_int : Integrable
      (fun u => q * (F u) ^ 2)
      (exteriorPrecisionReferenceTilt μout μone aout w) := by
    simpa [mul_comm] using hF_int.const_mul q
  rw [hdis]
  calc
    (∫ u, (∫ x, f (u, x) ∂referenceTilt μone (w u))
        ∂exteriorPrecisionReferenceTilt μout μone aout w) ≤
        ∫ u, q * (F u) ^ 2
          ∂exteriorPrecisionReferenceTilt μout μone aout w :=
      integral_mono hinner_int hupper_int hpoint
    _ = q * (∫ u, (F u) ^ 2
        ∂exteriorPrecisionReferenceTilt μout μone aout w) := by
      rw [integral_const_mul]

theorem sum_integral_fullPrecision_lowInverse_response_le
    {ι Ωout Ωone : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ωout] [MeasurableSpace Ωone]
    (μout : Measure Ωout) (μone : Measure Ωone)
    [IsProbabilityMeasure μout] [IsProbabilityMeasure μone]
    (aout : Ωout → ℝ) (w : Ωout → Ωone → ℝ)
    (threshold : ℝ) (t : Ωone → ℝ) (F : ι → Ωout → ℝ) (q B : ℝ)
    (haout : ∀ u, 0 ≤ aout u)
    (hw_nonneg : ∀ u x, 0 ≤ w u x)
    (hw_int : ∀ u, Integrable (w u) μone)
    (hw_norm_pos : ∀ u, 0 < ∫ x, w u x ∂μone)
    (houter_int : Integrable
      (exteriorPrecisionWeight μone aout w) μout)
    (hfull_int : Integrable
      (fullPrecisionWeight aout w) (μout.prod μone))
    (hfull_norm_pos : 0 < ∫ z, fullPrecisionWeight aout w z
      ∂(μout.prod μone))
    (houter_prob : IsProbabilityMeasure
      (exteriorPrecisionReferenceTilt μout μone aout w))
    (hF_int : ∀ j, Integrable
      (fun u => (F j u) ^ 2)
      (exteriorPrecisionReferenceTilt μout μone aout w))
    (hinner_int : ∀ j, Integrable
      (fun u => ∫ x, lowInverseFactor threshold t x * (F j u) ^ 2
        ∂referenceTilt μone (w u))
      (exteriorPrecisionReferenceTilt μout μone aout w))
    (hmoment : ∀ (j : ι) u, (∫ x, lowInverseFactor threshold t x
      ∂referenceTilt μone (w u)) ≤ q)
    (hq : 0 ≤ q)
    (hf_int : ∀ j, Integrable
      (fun z => lowInverseResponseTest threshold t (F j) z *
        fullPrecisionWeight aout w z) (μout.prod μone))
    (hface : ∀ u, ∑ j : ι, (F j u) ^ 2 ≤ B)
    (hB : 0 ≤ B) :
    ∑ j : ι, (∫ z, lowInverseResponseTest threshold t (F j) z
      ∂fullPrecisionReferenceTilt μout μone aout w) ≤ q * B := by
  letI : IsProbabilityMeasure
      (exteriorPrecisionReferenceTilt μout μone aout w) := houter_prob
  have hsingle : ∀ j, (∫ z, lowInverseResponseTest threshold t (F j) z
      ∂fullPrecisionReferenceTilt μout μone aout w) ≤
      q * (∫ u, (F j u) ^ 2
        ∂exteriorPrecisionReferenceTilt μout μone aout w) := by
    intro j
    exact integral_fullPrecision_lowInverse_response_le μout μone aout w
      threshold t (F j) q haout hw_nonneg hw_int hw_norm_pos houter_int
      hfull_int hfull_norm_pos (hF_int j) (hinner_int j)
      (fun u => hmoment j u) hq (hf_int j)
  have hsum_int : Integrable
      (fun u => ∑ j, (F j u) ^ 2)
      (exteriorPrecisionReferenceTilt μout μone aout w) := by
    exact integrable_finset_sum Finset.univ (fun j _ => hF_int j)
  have hsum_bound :
      (∫ u, ∑ j, (F j u) ^ 2
        ∂exteriorPrecisionReferenceTilt μout μone aout w) ≤ B := by
    calc
      (∫ u, ∑ j, (F j u) ^ 2
          ∂exteriorPrecisionReferenceTilt μout μone aout w) ≤
          ∫ _u, B ∂exteriorPrecisionReferenceTilt μout μone aout w :=
        integral_mono hsum_int (integrable_const B) (fun u => hface u)
      _ = B := by simp
  calc
    ∑ j, (∫ z, lowInverseResponseTest threshold t (F j) z
        ∂fullPrecisionReferenceTilt μout μone aout w) ≤
        ∑ j, q * (∫ u, (F j u) ^ 2
          ∂exteriorPrecisionReferenceTilt μout μone aout w) :=
      Finset.sum_le_sum (fun j _ => hsingle j)
    _ = q * (∫ u, ∑ j, (F j u) ^ 2
          ∂exteriorPrecisionReferenceTilt μout μone aout w) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [integral_finset_sum Finset.univ (fun j _ => hF_int j)]
    _ ≤ q * B := mul_le_mul_of_nonneg_left hsum_bound hq

end
end RecognitionPhysics.Derivation.Foundation.WilsonCompressedClippingMoment
