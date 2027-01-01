import RecognitionPhysics.Derivation.Foundation.NativePhotonRawSlopeMultiplier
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

variable {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
  (hg : sqrtOnePhoton hCE h ≠ 0)

def slopeValue (ell : ℝ) (ψ : Carrier) : Carrier :=
  (sourceEmbedding (sqrtOnePhoton hCE h) hg).equivRange.symm
    ⟨slopeMultiplier ell ‖sqrtOnePhoton hCE h‖
        (sourceEmbedding (sqrtOnePhoton hCE h) hg ψ),
      multiplier_preserves_range (normalized (sqrtOnePhoton hCE h))
        (normalized_norm _ hg) _ ψ _
        (slopeMultiplier_ae ell ‖sqrtOnePhoton hCE h‖ _)⟩

theorem embedding_slopeValue (ell : ℝ) (ψ : Carrier) :
    sourceEmbedding (sqrtOnePhoton hCE h) hg (slopeValue hCE h hg ell ψ) =
      slopeMultiplier ell ‖sqrtOnePhoton hCE h‖
        (sourceEmbedding (sqrtOnePhoton hCE h) hg ψ) := by
  exact congrArg Subtype.val
    ((sourceEmbedding (sqrtOnePhoton hCE h) hg).equivRange.apply_symm_apply _)

theorem slopeValue_norm_le (ell : ℝ) (ψ : Carrier) :
    ‖slopeValue hCE h hg ell ψ‖ ≤ ‖ψ‖ := by
  rw [← (sourceEmbedding (sqrtOnePhoton hCE h) hg).norm_map
    (slopeValue hCE h hg ell ψ), embedding_slopeValue]
  exact (slopeMultiplier_norm_le _ _ _).trans_eq
    ((sourceEmbedding (sqrtOnePhoton hCE h) hg).norm_map ψ)

def slopeLinear (ell : ℝ) : Carrier →ₗ[ℂ] Carrier where
  toFun := slopeValue hCE h hg ell
  map_add' ψ χ := by
    apply (sourceEmbedding (sqrtOnePhoton hCE h) hg).injective
    simp only [map_add, embedding_slopeValue]
  map_smul' c ψ := by
    let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
    let M := slopeMultiplier ell ‖sqrtOnePhoton hCE h‖
    apply E.injective
    change E (slopeValue hCE h hg ell (c • ψ)) =
      E (c • slopeValue hCE h hg ell ψ)
    rw [E.map_smul, embedding_slopeValue, embedding_slopeValue]
    change M (E (c • ψ)) = c • M (E ψ)
    rw [E.map_smul, M.map_smul]

def rawSlope (ell : ℝ) : Carrier →L[ℂ] Carrier :=
  (slopeLinear hCE h hg ell).mkContinuous 1 (fun ψ => by
    simpa only [one_mul] using slopeValue_norm_le hCE h hg ell ψ)

theorem rawSlope_apply (ell : ℝ) (ψ : Carrier) :
    rawSlope hCE h hg ell ψ = slopeValue hCE h hg ell ψ := rfl

theorem rawSlope_coordinate (ell : ℝ) (ψ : Carrier) :
    sourceEmbedding (sqrtOnePhoton hCE h) hg (rawSlope hCE h hg ell ψ)
      =ᵐ[standardGaussian] fun x =>
        (rawFSlope (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) •
          sourceEmbedding (sqrtOnePhoton hCE h) hg ψ x := by
  rw [rawSlope_apply, embedding_slopeValue]
  exact slopeMultiplier_ae _ _ _

theorem rawSlope_norm_le (ell : ℝ) : ‖rawSlope hCE h hg ell‖ ≤ 1 := by
  exact (rawSlope hCE h hg ell).opNorm_le_bound zero_le_one (fun ψ => by
    simpa only [one_mul, rawSlope_apply] using slopeValue_norm_le hCE h hg ell ψ)

theorem rawSlope_pairing (ell : ℝ) (χ ψ : Carrier) :
    inner ℂ χ (rawSlope hCE h hg ell ψ) =
      ∫ x, (rawFSlope (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) *
        inner ℂ (sourceEmbedding (sqrtOnePhoton hCE h) hg χ x)
          (sourceEmbedding (sqrtOnePhoton hCE h) hg ψ x) ∂standardGaussian := by
  rw [← (sourceEmbedding (sqrtOnePhoton hCE h) hg).inner_map_map,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rawSlope_coordinate hCE h hg ell ψ] with x hx
  rw [hx, inner_smul_right]

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawPhaseWork
