import RecognitionPhysics.Derivation.Foundation.NativePhotonRawOnFree

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumExpectation

open MeasureTheory NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonExponentialVector NativePhotonGaussianEmbedding
open NativePhotonRawOnFree NativePhotonWeightedInsertion
open NativePhotonWeightedFieldHamiltonian
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ GaussianCarrier := inferInstance

theorem exponentialVector_zero_eq_vacuum :
    exponentialVector (0 : Sector 1) = vacuum := by
  apply lp.ext
  funext n
  cases n with
  | zero => exact vacuum_zero.symm
  | succ n =>
    rw [vacuum_succ]
    apply norm_eq_zero.mp
    have h := exponentialSector_norm_sq_le (0 : Sector 1) (n + 1)
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_pow (by omega : n + 1 ≠ 0), zero_div] at h
    change ‖exponentialSector 0 (n + 1)‖ = 0
    nlinarith [norm_nonneg (exponentialSector (0 : Sector 1) (n + 1))]

theorem sourceEmbedding_vacuum_ae (g : Sector 1) (hg : g ≠ 0) :
    sourceEmbedding g hg vacuum =ᵐ[standardGaussian]
      fun _ : ℝ => vacuum := by
  rw [← exponentialVector_zero_eq_vacuum]
  change embedding (normalized g) (normalized_norm g hg)
    (exponentialVector 0) =ᵐ[standardGaussian] _
  rw [embedding_exponential]
  filter_upwards [splitVector_ae (normalized g) 0] with x hx
  rw [hx]
  simp [splitExponential, parallel, perpendicular, gaussianExponential,
    exponentialVector_zero_eq_vacuum]

theorem rawOnFree_vacuum_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) :
    inner ℂ vacuum
      (rawOnFree hCE h hg ell (domainVacuum hCE)) =
      ∫ x : ℝ, (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ)
        ∂standardGaussian := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  rw [← E.inner_map_map vacuum
    (rawOnFree hCE h hg ell (domainVacuum hCE)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sourceEmbedding_vacuum_ae (sqrtOnePhoton hCE h) hg,
    rawOnFree_coordinate hCE h hg ell (domainVacuum hCE)] with x hv hr
  change E vacuum x = vacuum at hv
  change E (rawOnFree hCE h hg ell (domainVacuum hCE)) x =
    (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) • E vacuum x at hr
  rw [hv, hr, hv, inner_smul_right, inner_self_eq_norm_sq_to_K,
    vacuum_norm]
  simp

theorem rawOnFree_vacuum_energy {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) :
    (inner ℂ vacuum
      (rawOnFree hCE h hg ell (domainVacuum hCE))).re =
      ∫ x : ℝ, rawF (ell + ‖sqrtOnePhoton hCE h‖ * x)
        ∂standardGaussian := by
  rw [rawOnFree_vacuum_inner]
  have hi := congrArg Complex.re
    (integral_ofReal (μ := standardGaussian) (f := fun x : ℝ =>
      rawF (ell + ‖sqrtOnePhoton hCE h‖ * x)))
  simpa using hi

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumExpectation
