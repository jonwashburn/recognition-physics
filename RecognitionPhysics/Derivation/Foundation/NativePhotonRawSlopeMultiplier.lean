import RecognitionPhysics.Derivation.Foundation.NativePhotonRawOnFree
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawPhaseWork

open MeasureTheory NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonGaussianEmbedding NativePhotonGaussianRange NativePhotonRawOnFree
open NativePhotonGaussianRawImage NativePhotonWeightedFieldHamiltonian
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped InnerProductSpace ENNReal

local instance (n : ℕ) : NormedAddCommGroup (Sector n) := inferInstance
local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedAddCommGroup Carrier := lp.normedAddCommGroup
local instance : NormedSpace ℂ Carrier := lp.instNormedSpace
local instance : InnerProductSpace ℂ Carrier := lp.instInnerProductSpace
local instance : NormedAddCommGroup GaussianCarrier := Lp.instNormedAddCommGroup
local instance : NormedSpace ℂ GaussianCarrier := Lp.instNormedSpace
local instance : InnerProductSpace ℂ GaussianCarrier := L2.innerProductSpace

def slopeWeight (ell scale x : ℝ) : ℂ := rawFSlope (ell + scale * x)

theorem slopeWeight_measurable (ell scale : ℝ) : Measurable (slopeWeight ell scale) := by
  unfold slopeWeight rawFSlope rawXSlope
  fun_prop

theorem slopeWeight_norm_le (ell scale x : ℝ) : ‖slopeWeight ell scale x‖ ≤ 1 := by
  rw [slopeWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rawFSlope_nonneg _)]
  exact rawFSlope_le_one _

def slopeMultiplier (ell scale : ℝ) : GaussianCarrier →L[ℂ] GaussianCarrier :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Carrier →L[ℂ] Carrier).holderL
    standardGaussian ∞ 2 2
    ((memLp_top_of_bound (slopeWeight_measurable ell scale).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (slopeWeight_norm_le ell scale))).toLp
        (slopeWeight ell scale))

theorem slopeMultiplier_ae (ell scale : ℝ) (ψ : GaussianCarrier) :
    slopeMultiplier ell scale ψ =ᵐ[standardGaussian]
      fun x => slopeWeight ell scale x • ψ x := by
  let hm := (slopeWeight_measurable ell scale).aestronglyMeasurable
    (μ := standardGaussian)
  let hb : ∀ᵐ x ∂standardGaussian, ‖slopeWeight ell scale x‖ ≤ 1 :=
    Filter.Eventually.of_forall (slopeWeight_norm_le ell scale)
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Carrier →L[ℂ] Carrier).coeFn_holder
    (r := 2) ((memLp_top_of_bound hm 1 hb).toLp (slopeWeight ell scale)) ψ,
    (memLp_top_of_bound hm 1 hb).coeFn_toLp] with x hx hy
  simpa only [slopeMultiplier, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply, hy] using hx

theorem slopeMultiplier_norm_le (ell scale : ℝ) (ψ : GaussianCarrier) :
    ‖slopeMultiplier ell scale ψ‖ ≤ ‖ψ‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [slopeMultiplier_ae ell scale ψ] with x hx
  rw [hx, norm_smul]
  exact (mul_le_mul_of_nonneg_right (slopeWeight_norm_le ell scale x)
    (norm_nonneg (ψ x))).trans_eq (one_mul _)

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawPhaseWork
