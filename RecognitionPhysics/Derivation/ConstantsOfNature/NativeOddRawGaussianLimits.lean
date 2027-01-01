import RecognitionPhysics.Derivation.Foundation.NativeRawContactMultiplier
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeOddCoherentResponse
open RecognitionPhysics.Cost.RawContactTail

theorem raw_difference_negative_tail (ell y q : ℝ) (hq : 4 ≤ q) :
    |rawF (ell + y - q) - rawF (y - q)| ≤
      16 * (1 + (ell + y)^2) / q + 16 * (1 + y^2) / q := by
  have h1 := rawF_bound (q := q) (y := ell + y) hq
  have h2 := rawF_bound (q := q) (y := y) hq
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem raw_difference_positive_tail (ell y q : ℝ) (hq : 4 ≤ q) :
    |rawF (ell + y + q) - rawF (y + q) - ell| ≤
      16 * (1 + (ell + y)^2) / q + 16 * (1 + y^2) / q := by
  have h1 := rawPositiveRemainder_bound (q := q) (Y := ell + y) hq
  have h2 := rawPositiveRemainder_bound (q := q) (Y := y) hq
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeOddCoherentResponse

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeOddGaussianRayLimits
open MeasureTheory Filter
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Foundation.NativeRawContactMultiplier
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open NativeOddCoherentResponse
open scoped Topology

def gaussianDifference (ell sigma t : ℝ) : ℝ :=
  ∫ x : ℝ, rawF (ell + sigma*x+t) - rawF (sigma*x+t) ∂standardGaussian

theorem raw_difference_bound (ell y t : ℝ) :
    |rawF (ell+y+t)-rawF (y+t)| ≤ |ell| := by
  have h := rawF_lipschitz.dist_le_mul (ell+y+t) (y+t)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul,
    show ell+y+t-(y+t)=ell by ring] using h

theorem raw_negative_limit (ell y : ℝ) :
    Tendsto (fun t : ℝ => rawF (ell+y-t)-rawF (y-t)) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ =>
      16*(1+(ell+y)^2)/t+16*(1+y^2)/t) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
    simpa only [zero_add] using
      (ht.const_div_atTop (16*(1+(ell+y)^2))).add
        (ht.const_div_atTop (16*(1+y^2)))
  have habs := squeeze_zero'
    (Eventually.of_forall fun t : ℝ => abs_nonneg
      (rawF (ell+y-t)-rawF (y-t)))
    ((eventually_ge_atTop (4:ℝ)).mono fun t ht =>
      raw_difference_negative_tail ell y t ht) hu
  exact (tendsto_iff_dist_tendsto_zero).2 (by simpa [Real.dist_eq] using habs)

theorem raw_positive_limit (ell y : ℝ) :
    Tendsto (fun t : ℝ => rawF (ell+y+t)-rawF (y+t)) atTop (𝓝 ell) := by
  have hu : Tendsto (fun t : ℝ =>
      16*(1+(ell+y)^2)/t+16*(1+y^2)/t) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
    simpa only [zero_add] using
      (ht.const_div_atTop (16*(1+(ell+y)^2))).add
        (ht.const_div_atTop (16*(1+y^2)))
  have habs := squeeze_zero'
    (Eventually.of_forall fun t : ℝ => abs_nonneg
      (rawF (ell+y+t)-rawF (y+t)-ell))
    ((eventually_ge_atTop (4:ℝ)).mono fun t ht =>
      raw_difference_positive_tail ell y t ht) hu
  exact (tendsto_iff_dist_tendsto_zero).2
    (by simpa only [Real.dist_eq, sub_sub, add_comm] using habs)

theorem gaussian_positive_limit (ell sigma : ℝ) :
    Tendsto (gaussianDifference ell sigma) atTop (𝓝 ell) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := standardGaussian) (F := fun t x : ℝ =>
      rawF (ell+sigma*x+t)-rawF (sigma*x+t))
    (f := fun _ : ℝ => ell) (fun _ : ℝ => |ell|)
    (Eventually.of_forall fun t =>
      ((rawF_lipschitz.continuous.comp (by fun_prop)).sub
        (rawF_lipschitz.continuous.comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using raw_difference_bound ell (sigma*x) t)
    (integrable_const _) (Eventually.of_forall fun x => raw_positive_limit ell (sigma*x))
  simpa [gaussianDifference] using h

theorem gaussian_negative_limit (ell sigma : ℝ) :
    Tendsto (fun t : ℝ => gaussianDifference ell sigma (-t)) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := standardGaussian) (F := fun t x : ℝ =>
      rawF (ell+sigma*x-t)-rawF (sigma*x-t))
    (f := fun _ : ℝ => (0:ℝ)) (fun _ : ℝ => |ell|)
    (Eventually.of_forall fun t =>
      ((rawF_lipschitz.continuous.comp (by fun_prop)).sub
        (rawF_lipschitz.continuous.comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, sub_eq_add_neg] using
        raw_difference_bound ell (sigma*x) (-t))
    (integrable_const _) (Eventually.of_forall fun x => raw_negative_limit ell (sigma*x))
  simpa [gaussianDifference, sub_eq_add_neg] using h

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeOddGaussianRayLimits
