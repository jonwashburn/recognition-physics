import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianRange
import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianRawImage

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawOnFree

open MeasureTheory NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonGaussianEmbedding NativePhotonGaussianRange
open NativePhotonGaussianRawImage NativePhotonWeightedFieldHamiltonian
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ GaussianCarrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
  (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ)

theorem physicalRawValue_mem_range (ψ : (freeEnergy hCE).domain) :
    physicalRawValue hCE h hg ell ψ ∈
      LinearMap.range (sourceEmbedding (sqrtOnePhoton hCE h) hg).toLinearMap :=
  multiplier_preserves_range (normalized (sqrtOnePhoton hCE h)) (normalized_norm _ hg)
    _ (ψ : Carrier) _ (physicalRawValue_ae hCE h hg ell ψ)

def nativeRawValue (ψ : (freeEnergy hCE).domain) : Carrier :=
  (sourceEmbedding (sqrtOnePhoton hCE h) hg).equivRange.symm
    ⟨physicalRawValue hCE h hg ell ψ, physicalRawValue_mem_range hCE h hg ell ψ⟩

theorem embedding_nativeRawValue (ψ : (freeEnergy hCE).domain) :
    sourceEmbedding (sqrtOnePhoton hCE h) hg (nativeRawValue hCE h hg ell ψ) =
      physicalRawValue hCE h hg ell ψ := by
  exact congrArg Subtype.val
    ((sourceEmbedding (sqrtOnePhoton hCE h) hg).equivRange.apply_symm_apply
      ⟨physicalRawValue hCE h hg ell ψ, physicalRawValue_mem_range hCE h hg ell ψ⟩)

theorem nativeRawValue_add (ψ φ : (freeEnergy hCE).domain) :
    nativeRawValue hCE h hg ell (ψ + φ) =
      nativeRawValue hCE h hg ell ψ + nativeRawValue hCE h hg ell φ := by
  apply (sourceEmbedding (sqrtOnePhoton hCE h) hg).injective
  rw [map_add, embedding_nativeRawValue, embedding_nativeRawValue, embedding_nativeRawValue]
  apply Lp.ext
  filter_upwards [physicalRawValue_ae hCE h hg ell (ψ + φ),
    physicalRawValue_ae hCE h hg ell ψ, physicalRawValue_ae hCE h hg ell φ,
    Lp.coeFn_add (sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier))
      (sourceEmbedding (sqrtOnePhoton hCE h) hg (φ : Carrier)),
    Lp.coeFn_add (physicalRawValue hCE h hg ell ψ) (physicalRawValue hCE h hg ell φ)]
    with x h1 h2 h3 h4 h5
  simp only [Submodule.coe_add, map_add] at h1
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, smul_add]

theorem nativeRawValue_smul (c : ℂ) (ψ : (freeEnergy hCE).domain) :
    nativeRawValue hCE h hg ell (c • ψ) = c • nativeRawValue hCE h hg ell ψ := by
  apply (sourceEmbedding (sqrtOnePhoton hCE h) hg).injective
  rw [map_smul, embedding_nativeRawValue, embedding_nativeRawValue]
  apply Lp.ext
  filter_upwards [physicalRawValue_ae hCE h hg ell (c • ψ),
    physicalRawValue_ae hCE h hg ell ψ,
    Lp.coeFn_smul c (sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier)),
    Lp.coeFn_smul c (physicalRawValue hCE h hg ell ψ)] with x h1 h2 h3 h4
  simp only [Submodule.coe_smul] at h1
  rw [(sourceEmbedding (sqrtOnePhoton hCE h) hg).map_smul c (ψ : Carrier)] at h1
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]
  exact smul_comm _ c _

def rawOnFree : (freeEnergy hCE).domain →ₗ[ℂ] Carrier where
  toFun := nativeRawValue hCE h hg ell
  map_add' := nativeRawValue_add hCE h hg ell
  map_smul' := nativeRawValue_smul hCE h hg ell

theorem rawOnFree_coordinate (ψ : (freeEnergy hCE).domain) :
    sourceEmbedding (sqrtOnePhoton hCE h) hg (rawOnFree hCE h hg ell ψ)
      =ᵐ[standardGaussian] fun x =>
        (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) •
          sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier) x := by
  change sourceEmbedding _ hg (nativeRawValue hCE h hg ell ψ) =ᵐ[standardGaussian] _
  rw [embedding_nativeRawValue]
  exact physicalRawValue_ae hCE h hg ell ψ

theorem rawOnFree_symmetric (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (rawOnFree hCE h hg ell ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (rawOnFree hCE h hg ell φ) := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  rw [← E.inner_map_map (rawOnFree hCE h hg ell ψ) (φ : Carrier),
    ← E.inner_map_map (ψ : Carrier) (rawOnFree hCE h hg ell φ), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rawOnFree_coordinate hCE h hg ell ψ,
    rawOnFree_coordinate hCE h hg ell φ] with x hψ hφ
  change E (rawOnFree hCE h hg ell ψ) x = _ at hψ
  change E (rawOnFree hCE h hg ell φ) x = _ at hφ
  rw [hψ, hφ, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem rawOnFree_nonneg (ψ : (freeEnergy hCE).domain) :
    0 ≤ (inner ℂ (ψ : Carrier) (rawOnFree hCE h hg ell ψ)).re := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  rw [← E.inner_map_map (ψ : Carrier) (rawOnFree hCE h hg ell ψ), L2.inner_def]
  have hre := integral_re
    (L2.integrable_inner (𝕜 := ℂ) (E (ψ : Carrier)) (E (rawOnFree hCE h hg ell ψ)))
  simp only [RCLike.re_eq_complex_re] at hre
  rw [← hre]
  apply integral_nonneg_of_ae
  filter_upwards [rawOnFree_coordinate hCE h hg ell ψ] with x hx
  change E (rawOnFree hCE h hg ell ψ) x = _ at hx
  rw [hx, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_nonneg (rawF_nonneg _)
  simpa only [RCLike.re_eq_complex_re] using
    (inner_self_nonneg (𝕜 := ℂ) (x := E (ψ : Carrier) x))

theorem rawOnFree_relative_bound (ψ : (freeEnergy hCE).domain)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ‖rawOnFree hCE h hg ell ψ‖ ≤ epsilon * ‖freeEnergy hCE ψ‖ +
      (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / epsilon + rawF ell) * ‖(ψ : Carrier)‖ := by
  rw [← (sourceEmbedding (sqrtOnePhoton hCE h) hg).norm_map]
  change ‖sourceEmbedding _ hg (nativeRawValue hCE h hg ell ψ)‖ ≤ _
  rw [embedding_nativeRawValue]
  exact physicalRaw_relative_bound hCE h hg ell ψ epsilon hepsilon

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawOnFree
