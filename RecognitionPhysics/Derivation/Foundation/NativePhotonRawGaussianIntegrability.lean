import RecognitionPhysics.Derivation.Foundation.NativeRawContactMultiplier
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonAtomicRawGaussianShift

open MeasureTheory ProbabilityTheory NativeRawContactMultiplier
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem rawGaussian_integrable (ell σ : ℝ) :
    Integrable (fun x : ℝ => rawF (ell + σ * x)) standardGaussian := by
  have hid : Integrable (fun x : ℝ => x) standardGaussian := by
    simpa only [standardGaussian] using
      (ProbabilityTheory.IsGaussian.integrable_fun_id
        (μ := gaussianReal 0 1))
  have hdom : Integrable (fun x : ℝ => |σ * x| + rawF ell)
      standardGaussian :=
    ((hid.const_mul σ).abs).add (integrable_const _)
  apply Integrable.mono' hdom
    ((rawF_lipschitz.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
  filter_upwards with x
  change |rawF (ell + σ * x)| ≤ |σ * x| + rawF ell
  rw [abs_of_nonneg (rawF_nonneg _)]
  exact rawF_shift_bound ell (σ * x)

end RecognitionPhysics.Derivation.Foundation.NativePhotonAtomicRawGaussianShift
