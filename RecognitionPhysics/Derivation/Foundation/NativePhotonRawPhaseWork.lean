import RecognitionPhysics.Derivation.Foundation.NativePhotonRawPhaseSlope
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawSlopeOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawPhaseWork

open MeasureTheory NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonGaussianEmbedding NativePhotonGaussianRange NativePhotonRawOnFree
open NativePhotonGaussianRawImage NativePhotonWeightedFieldHamiltonian
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped InnerProductSpace ENNReal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ GaussianCarrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
  (hg : sqrtOnePhoton hCE h ≠ 0)

theorem raw_pairing (ell : ℝ) (χ : Carrier) (ψ : (freeEnergy hCE).domain) :
    inner ℂ χ (rawOnFree hCE h hg ell ψ) =
      ∫ x, (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) *
        inner ℂ (sourceEmbedding (sqrtOnePhoton hCE h) hg χ x)
          (sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier) x)
        ∂standardGaussian := by
  rw [← (sourceEmbedding (sqrtOnePhoton hCE h) hg).inner_map_map,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rawOnFree_coordinate hCE h hg ell ψ] with x hx
  rw [hx, inner_smul_right]

theorem rawLoad_hasDerivAt (ell : ℝ) (χ : Carrier) (ψ : (freeEnergy hCE).domain) :
    HasDerivAt (fun t : ℝ => inner ℂ χ (rawOnFree hCE h hg t ψ))
      (inner ℂ χ (rawSlope hCE h hg ell (ψ : Carrier))) ell := by
  let E : Carrier →ₗᵢ[ℂ] GaussianCarrier := sourceEmbedding (sqrtOnePhoton hCE h) hg
  let s : ℝ := ‖sqrtOnePhoton hCE h‖
  let w : ℝ → ℂ := fun x => inner ℂ (E χ x) (E (ψ : Carrier) x)
  have hw : Integrable w standardGaussian := L2.integrable_inner _ _
  let F : ℝ → ℝ → ℂ := fun t x => (rawF (t + s * x) : ℂ) * w x
  let F' : ℝ → ℝ → ℂ := fun t x => (rawFSlope (t + s * x) : ℂ) * w x
  have hFm (t : ℝ) : AEStronglyMeasurable (F t) standardGaussian := by
    exact ((Complex.continuous_ofReal.comp
      (NativeRawContactMultiplier.rawF_lipschitz.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable).mul
          hw.aestronglyMeasurable
  have hFi : Integrable (F ell) standardGaussian := by
    apply (L2.integrable_inner (E χ) (E (rawOnFree hCE h hg ell ψ))).congr
    filter_upwards [rawOnFree_coordinate hCE h hg ell ψ] with x hx
    change inner ℂ (E χ x) (E (rawOnFree hCE h hg ell ψ) x) = F ell x
    rw [hx, inner_smul_right]
  have hF'm : AEStronglyMeasurable (F' ell) standardGaussian :=
    (slopeWeight_measurable ell s).aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂standardGaussian, ∀ t ∈ Metric.ball ell 1,
      ‖F' t x‖ ≤ ‖w x‖ := Filter.Eventually.of_forall fun x t _ => by
    change ‖slopeWeight t s x * w x‖ ≤ ‖w x‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (slopeWeight_norm_le t s x)
      (norm_nonneg _)).trans_eq (one_mul _)
  have hdiff : ∀ᵐ x ∂standardGaussian, ∀ t ∈ Metric.ball ell 1,
      HasDerivAt (fun y => F y x) (F' t x) t := by
    exact Filter.Eventually.of_forall fun x t _ => by
      simpa only [F, F', Function.comp_def, mul_one] using
        (((hasDerivAt_rawF (t + s * x)).comp t
          ((hasDerivAt_id t).add_const (s * x))).ofReal_comp.mul_const (w x))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussian) (F := F) (F' := F') (bound := fun x => ‖w x‖)
    (by norm_num : (0 : ℝ) < 1) (Filter.Eventually.of_forall hFm) hFi hF'm
    hbound hw.norm hdiff).2
  simpa only [raw_pairing, rawSlope_pairing, F, F', w, s, E] using hd

def RawPhaseCommutator (ell : ℝ) (k : Sector 1) : Prop :=
  ∀ ψ χ : (freeEnergy hCE).domain,
    inner ℂ (rawOnFree hCE h hg ell ψ) (fieldOnFree hCE k χ) -
      inner ℂ (fieldOnFree hCE k ψ) (rawOnFree hCE h hg ell χ) =
        (inner ℂ (sqrtOnePhoton hCE h) (sqrtOnePhoton hCE k) -
          inner ℂ (sqrtOnePhoton hCE k) (sqrtOnePhoton hCE h)) *
        inner ℂ (ψ : Carrier) (rawSlope hCE h hg ell (χ : Carrier))

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawPhaseWork
