import RecognitionPhysics.Derivation.Foundation.WilsonTiltedReferenceLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RecognitionPhysics.Derivation.Foundation.WilsonCompletionReferenceLaw

open MeasureTheory
open WilsonTiltedReferenceLaw
open scoped BigOperators ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def completionWeight (c : ℤ → ℝ) (k : ℤ → Ω → ℝ) (x : Ω) : ℝ :=
  ∑' n, c n * k n x

def thetaWeight (k : ℤ → Ω → ℝ) (x : Ω) : ℝ := ∑' n, k n x

theorem summable_completion_weight (c : ℤ → ℝ) (k : ℤ → Ω → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) (hk : ∀ n x, 0 ≤ k n x)
    (hs : ∀ x, Summable (fun n => k n x)) (x : Ω) :
    Summable (fun n => c n * k n x) := by
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n).1 (hk n x))
    (fun n => by simpa using mul_le_mul_of_nonneg_right (hc n).2 (hk n x)) (hs x)

theorem completion_weight_bounds (c : ℤ → ℝ) (k : ℤ → Ω → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) (hc0 : c 0 = 1)
    (hk : ∀ n x, 0 ≤ k n x) (hk0 : ∀ x, k 0 x = 1)
    (hs : ∀ x, Summable (fun n => k n x)) (x : Ω) :
    1 ≤ completionWeight c k x ∧ completionWeight c k x ≤ thetaWeight k x := by
  have hsum := summable_completion_weight c k hc hk hs x
  constructor
  · have h := hsum.le_tsum 0 (fun n _ => mul_nonneg (hc n).1 (hk n x))
    simpa only [completionWeight, hc0, hk0, mul_one] using h
  · exact hsum.tsum_le_tsum
      (fun n => by simpa using mul_le_mul_of_nonneg_right (hc n).2 (hk n x))
      (hs x)

theorem measurable_completion_weight (c : ℤ → ℝ) (k : ℤ → Ω → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) (hk : ∀ n x, 0 ≤ k n x)
    (hs : ∀ x, Summable (fun n => k n x)) (hm : ∀ n, Measurable (k n)) :
    Measurable (completionWeight c k) := by
  have h := (Measurable.ennreal_tsum (fun n =>
    ((hm n).const_mul (c n)).ennreal_ofReal)).ennreal_toReal
  convert h using 1
  funext x
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (hc n).1 (hk n x))
    (summable_completion_weight c k hc hk hs x), ENNReal.toReal_ofReal]
  · rfl
  · exact tsum_nonneg (fun n => mul_nonneg (hc n).1 (hk n x))

theorem integrable_completion_weight (μ : Measure Ω) (c : ℤ → ℝ) (k : ℤ → Ω → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) (hc0 : c 0 = 1)
    (hk : ∀ n x, 0 ≤ k n x) (hk0 : ∀ x, k 0 x = 1)
    (hs : ∀ x, Summable (fun n => k n x)) (hm : ∀ n, Measurable (k n))
    (hθ : Integrable (thetaWeight k) μ) : Integrable (completionWeight c k) μ := by
  apply hθ.mono' (measurable_completion_weight c k hc hk hs hm).aestronglyMeasurable
  filter_upwards [] with x
  have hb := completion_weight_bounds c k hc hc0 hk hk0 hs x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one hb.1)] using hb.2

theorem completion_normalizer_series (μ : Measure Ω)
    (c : ℤ → ℝ) (k : ℤ → Ω → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) (hk : ∀ n x, 0 ≤ k n x)
    (hs : ∀ x, Summable (fun n => k n x)) (hm : ∀ n, Measurable (k n))
    (hθ : Integrable (thetaWeight k) μ) :
    HasSum (fun n => c n * ∫ x, k n x ∂μ) (∫ x, completionWeight c k x ∂μ) := by
  have h := hasSum_integral_of_dominated_convergence (μ := μ) k
    (fun n => ((hm n).const_mul (c n)).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc n).1 (hk n x))]
      simpa using mul_le_mul_of_nonneg_right (hc n).2 (hk n x)))
    (ae_of_all _ hs) hθ
    (ae_of_all _ (fun x => (summable_completion_weight c k hc hk hs x).hasSum))
  simpa only [integral_const_mul] using h

theorem completion_reference_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℤ → ℝ) (k : ℤ → Ω → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) (hc0 : c 0 = 1)
    (hk : ∀ n x, 0 ≤ k n x) (hk0 : ∀ x, k 0 x = 1)
    (hs : ∀ x, Summable (fun n => k n x)) (hm : ∀ n, Measurable (k n))
    (hθ : Integrable (thetaWeight k) μ) (hθ9 : (∫ x, thetaWeight k x ∂μ) ≤ 9) :
    IsProbabilityMeasure (referenceTilt μ (completionWeight c k)) ∧
      (∀ x, (1 : ℝ) / 9 ≤ completionWeight c k x / (∫ y, completionWeight c k y ∂μ) ∧
        completionWeight c k x / (∫ y, completionWeight c k y ∂μ) ≤ thetaWeight k x) := by
  have hw := integrable_completion_weight μ c k hc hc0 hk hk0 hs hm hθ
  have hb := completion_weight_bounds c k hc hc0 hk hk0 hs
  exact ⟨referenceTilt_isProbabilityMeasure μ _ _ hw hθ
      (fun x => (hb x).1) (fun x => (hb x).2) hθ9,
    reference_density_bounds μ _ _ hw hθ (fun x => (hb x).1) (fun x => (hb x).2) hθ9⟩

end
end RecognitionPhysics.Derivation.Foundation.WilsonCompletionReferenceLaw
