import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianPhysicalField
import RecognitionPhysics.Derivation.Foundation.NativeRawContactMultiplier

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianRawImage

open MeasureTheory NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonWeightedFieldHamiltonian NativePhotonGaussianEmbedding
open NativePhotonGaussianPhysicalField NativeRawContactMultiplier
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem physicalRaw_memLp {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) (ψ : (freeEnergy hCE).domain) :
    MemLp (fun x : ℝ => (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) •
      sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier) x) 2 standardGaussian := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  have hc : MemLp (fun x : ℝ => ((‖sqrtOnePhoton hCE h‖ * x : ℝ) : ℂ) •
      E (ψ : Carrier) x) 2 standardGaussian := by
    simpa only [Complex.ofReal_mul] using physical_coordinate_memLp hCE h hg ψ
  have hm : AEStronglyMeasurable (fun x : ℝ => rawF (ell + ‖sqrtOnePhoton hCE h‖ * x))
      standardGaussian :=
    (rawF_lipschitz.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  apply (hc.norm.add ((Lp.memLp (E (ψ : Carrier))).norm.const_mul (rawF ell))).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).smul
      (Lp.aestronglyMeasurable _))
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.add_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (rawF_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right
      (rawF_shift_bound ell (‖sqrtOnePhoton hCE h‖ * x))
      (norm_nonneg (E (ψ : Carrier) x))]

def physicalRawValue {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) (ψ : (freeEnergy hCE).domain) :
    GaussianCarrier := (physicalRaw_memLp hCE h hg ell ψ).toLp _

theorem physicalRawValue_ae {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) (ψ : (freeEnergy hCE).domain) :
    physicalRawValue hCE h hg ell ψ =ᵐ[standardGaussian] fun x : ℝ =>
      (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) •
        sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier) x :=
  (physicalRaw_memLp hCE h hg ell ψ).coeFn_toLp

theorem physicalRaw_centered_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) (ψ : (freeEnergy hCE).domain) :
    ‖physicalRawValue hCE h hg ell ψ - (rawF ell : ℂ) •
      sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier)‖ ≤
        ‖fieldOnFree hCE h ψ‖ := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  change ‖physicalRawValue hCE h hg ell ψ - (rawF ell : ℂ) • E (ψ : Carrier)‖ ≤
    ‖fieldOnFree hCE h ψ‖
  rw [← E.norm_map (fieldOnFree hCE h ψ)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [physicalRawValue_ae hCE h hg ell ψ,
    physical_field_coordinate hCE h hg ψ,
    Lp.coeFn_sub (physicalRawValue hCE h hg ell ψ) ((rawF ell : ℂ) • E (ψ : Carrier)),
    Lp.coeFn_smul (rawF ell : ℂ) (E (ψ : Carrier))] with x h1 h2 h3 h4
  change E (fieldOnFree hCE h ψ) x = _ at h2
  change physicalRawValue hCE h hg ell ψ x =
    (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) • E (ψ : Carrier) x at h1
  simp only [h3, Pi.sub_apply, h1, h4, Pi.smul_apply, h2,
    ← sub_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hb := rawF_lipschitz.dist_le_mul (ell + ‖sqrtOnePhoton hCE h‖ * x) ell
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left] using hb

theorem physicalRaw_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) (ψ : (freeEnergy hCE).domain) :
    ‖physicalRawValue hCE h hg ell ψ‖ ≤ ‖fieldOnFree hCE h ψ‖ +
      rawF ell * ‖(ψ : Carrier)‖ := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  have hn := norm_add_le (physicalRawValue hCE h hg ell ψ -
    (rawF ell : ℂ) • E (ψ : Carrier)) ((rawF ell : ℂ) • E (ψ : Carrier))
  rw [sub_add_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rawF_nonneg _), E.norm_map] at hn
  linarith [physicalRaw_centered_norm_le hCE h hg ell ψ]

theorem physicalRaw_relative_bound {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) (ψ : (freeEnergy hCE).domain)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ‖physicalRawValue hCE h hg ell ψ‖ ≤ epsilon * ‖freeEnergy hCE ψ‖ +
      (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / epsilon + rawF ell) * ‖(ψ : Carrier)‖ := by
  have hf := fieldOnFree_norm_le hCE h ψ epsilon hepsilon
  have hr := physicalRaw_norm_le hCE h hg ell ψ
  nlinarith

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianRawImage
