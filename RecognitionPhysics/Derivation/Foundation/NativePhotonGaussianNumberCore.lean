import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianFieldCore
import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialNumberCore

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianNumberCore

open MeasureTheory NativePhotonPhysicalField NativePhotonNumberOperator
open NativePhotonExponentialVector NativePhotonExponentialEigenvector
open NativePhotonCreation NativePhotonFockOperators NativePhotonGaussianEmbedding
open NativePhotonGaussianFieldCore NativePhotonGaussianMoments
open NativePhotonCanonicalDomains
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst
open GaussianExponentialKernel NativePhotonExponentialGram
open scoped InnerProductSpace ENNReal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem numberOperator_exponential (g : Sector 1) :
    numberOperator ⟨exponentialVector g, exponentialVector_mem_numberOperator g⟩ =
      exponentialCreation g g := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
      simp [exponentialCreation]
  | succ n =>
      change ((n + 1 : ℕ) : ℂ) • exponentialSector g (n + 1) =
        createSector n g (exponentialSector g n)
      rw [exponentialSector_succ]
      simp only [smul_smul]
      have hn : ((n : ℂ) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero n
      field_simp
      exact one_smul ℂ _

theorem exponentialCreation_norm_sq_general (p g : Sector 1) :
    ‖exponentialCreation p g‖ ^ 2 =
      (‖p‖ ^ 2 + ‖parallel p g‖ ^ 2) * ‖exponentialVector g‖ ^ 2 := by
  rw [exponentialCreation, creation_norm_sq_eq p (exponentialVector g)
    (exponentialVector_mem_creation g p) (exponentialVector_mem_annihilation g p),
    annihilation_exponentialVector, norm_smul, mul_pow]
  unfold parallel
  ring

def orthogonalCreationSplit (u p g : Sector 1) (x : ℝ) : Carrier :=
  gaussianExponential (parallel u g) x •
    exponentialCreation p (perpendicular u g)

theorem orthogonalCreationSplit_memLp (u p g : Sector 1) :
    MemLp (orthogonalCreationSplit u p g) 2 standardGaussian := by
  apply (gaussianExponential_memLp (parallel u g)).of_le_mul
    ((gaussianExponential_memLp (parallel u g)).aestronglyMeasurable.smul_const _)
    (c := ‖exponentialCreation p (perpendicular u g)‖)
  exact Filter.Eventually.of_forall fun x => by
    simp only [orthogonalCreationSplit, norm_smul, mul_comm, le_refl]

def orthogonalCreationVector (u p g : Sector 1) : GaussianCarrier :=
  (orthogonalCreationSplit_memLp u p g).toLp (orthogonalCreationSplit u p g)

theorem orthogonalCreationVector_ae (u p g : Sector 1) :
    orthogonalCreationVector u p g =ᵐ[standardGaussian]
      orthogonalCreationSplit u p g :=
  (orthogonalCreationSplit_memLp u p g).coeFn_toLp

theorem parallel_perpendicular_of_orthogonal
    (u p h : Sector 1) (hp : inner ℂ u p = 0) :
    parallel p (perpendicular u h) = parallel p h := by
  have hpu : inner ℂ p u = 0 := by
    have h := congrArg (starRingEnd ℂ) hp
    simpa only [inner_conj_symm, map_zero] using h
  simp only [parallel, perpendicular, inner_sub_right, inner_smul_right, hpu, mul_zero,
    sub_zero]

theorem split_orthogonalCreation_inner
    (u : Sector 1) (hu : ‖u‖ = 1) (p : Sector 1)
    (hp : inner ℂ u p = 0) (h g : Sector 1) :
    inner ℂ (splitVector u h) (orthogonalCreationVector u p g) =
      inner ℂ (exponentialVector h) (exponentialCreation p g) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℂ (gaussianExponential (parallel u h) x)
          (gaussianExponential (parallel u g) x) *
        inner ℂ (exponentialVector (perpendicular u h))
          (exponentialCreation p (perpendicular u g)) ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [splitVector_ae u h, orthogonalCreationVector_ae u p g]
        with x hh hg
      rw [hh, hg]
      simp only [splitExponential, orthogonalCreationSplit, inner_smul_left,
        inner_smul_right, RCLike.inner_apply']
      ring
    _ = Complex.exp (starRingEnd ℂ (parallel u h) * parallel u g) *
        inner ℂ (exponentialVector (perpendicular u h))
          (exponentialCreation p (perpendicular u g)) := by
      rw [integral_mul_const, gaussianExponential_inner_integral]
    _ = starRingEnd ℂ (parallel p h) *
        Complex.exp (inner ℂ h g) := by
      rw [exponentialCreation_pairing,
        parallel_perpendicular_of_orthogonal u p h hp,
        exponentialVector_inner]
      calc
        Complex.exp (starRingEnd ℂ (parallel u h) * parallel u g) *
            (starRingEnd ℂ (parallel p h) *
              Complex.exp (inner ℂ (perpendicular u h) (perpendicular u g))) =
            starRingEnd ℂ (parallel p h) *
              (Complex.exp (starRingEnd ℂ (parallel u h) * parallel u g) *
                Complex.exp (inner ℂ (perpendicular u h) (perpendicular u g))) := by ring
        _ = starRingEnd ℂ (parallel p h) *
              Complex.exp (starRingEnd ℂ (parallel u h) * parallel u g +
                inner ℂ (perpendicular u h) (perpendicular u g)) := by
            rw [Complex.exp_add]
        _ = _ := by rw [split_inner u hu]
    _ = _ := by
      rw [exponentialCreation_pairing, exponentialVector_inner]

theorem orthogonalCreationVector_inner_self (u p g : Sector 1) :
    inner ℂ (orthogonalCreationVector u p g)
      (orthogonalCreationVector u p g) =
      Complex.exp (starRingEnd ℂ (parallel u g) * parallel u g) *
        inner ℂ (exponentialCreation p (perpendicular u g))
          (exponentialCreation p (perpendicular u g)) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℂ (gaussianExponential (parallel u g) x)
          (gaussianExponential (parallel u g) x) *
        inner ℂ (exponentialCreation p (perpendicular u g))
          (exponentialCreation p (perpendicular u g)) ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [orthogonalCreationVector_ae u p g] with x hx
      rw [hx]
      simp only [orthogonalCreationSplit, inner_smul_left, inner_smul_right,
        RCLike.inner_apply']
      ring
    _ = _ := by rw [integral_mul_const, gaussianExponential_inner_integral]

theorem split_norm_sq (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    ‖g‖ ^ 2 = ‖parallel u g‖ ^ 2 + ‖perpendicular u g‖ ^ 2 := by
  have h := split_inner u hu g g
  simp only [inner_self_eq_norm_sq_to_K] at h
  have ha : starRingEnd ℂ (parallel u g) * parallel u g =
      (‖parallel u g‖ : ℂ) ^ 2 := by
    simpa only [RCLike.inner_apply'] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (parallel u g))
  rw [ha] at h
  have h' : ((‖parallel u g‖ ^ 2 + ‖perpendicular u g‖ ^ 2 : ℝ) : ℂ) =
      ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective h'.symm

theorem orthogonalCreationVector_norm_sq
    (u : Sector 1) (hu : ‖u‖ = 1) (p : Sector 1)
    (hp : inner ℂ u p = 0) (g : Sector 1) :
    ‖orthogonalCreationVector u p g‖ ^ 2 =
      ‖exponentialCreation p g‖ ^ 2 := by
  have hi := orthogonalCreationVector_inner_self u p g
  have ha : starRingEnd ℂ (parallel u g) * parallel u g =
      (‖parallel u g‖ : ℂ) ^ 2 := by
    simpa only [RCLike.inner_apply'] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (parallel u g))
  have hvec : ‖orthogonalCreationVector u p g‖ ^ 2 =
      Real.exp (‖parallel u g‖ ^ 2) *
        ‖exponentialCreation p (perpendicular u g)‖ ^ 2 := by
    rw [ha] at hi
    simp only [inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal] at hi
    exact_mod_cast hi
  rw [hvec, exponentialCreation_norm_sq_general,
    exponentialCreation_norm_sq_general, exponentialVector_norm_sq,
    exponentialVector_norm_sq,
    parallel_perpendicular_of_orthogonal u p g hp]
  calc
    Real.exp (‖parallel u g‖ ^ 2) *
        ((‖p‖ ^ 2 + ‖parallel p g‖ ^ 2) *
          Real.exp (‖perpendicular u g‖ ^ 2)) =
        (‖p‖ ^ 2 + ‖parallel p g‖ ^ 2) *
          (Real.exp (‖parallel u g‖ ^ 2) *
            Real.exp (‖perpendicular u g‖ ^ 2)) := by ring
    _ = (‖p‖ ^ 2 + ‖parallel p g‖ ^ 2) *
          Real.exp (‖parallel u g‖ ^ 2 + ‖perpendicular u g‖ ^ 2) := by
      rw [Real.exp_add]
    _ = _ := by rw [← split_norm_sq u hu g]

theorem embedding_orthogonalCreation_exponential
    (u : Sector 1) (hu : ‖u‖ = 1) (p : Sector 1)
    (hp : inner ℂ u p = 0) (g : Sector 1) :
    embedding u hu (exponentialCreation p g) = orthogonalCreationVector u p g := by
  have hpair := embedding_pairing_of_exponentials u hu
    (orthogonalCreationVector u p g) (exponentialCreation p g)
    (fun h => by
      rw [embedding_exponential,
        split_orthogonalCreation_inner u hu p hp h g])
    (exponentialCreation p g)
  have hr : RCLike.re
      (inner ℂ (embedding u hu (exponentialCreation p g))
        (orthogonalCreationVector u p g)) =
      ‖exponentialCreation p g‖ ^ 2 := by
    rw [hpair, inner_self_eq_norm_sq]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hn := norm_sub_sq (𝕜 := ℂ)
    (embedding u hu (exponentialCreation p g))
    (orthogonalCreationVector u p g)
  rw [(embedding u hu).norm_map, hr,
    orthogonalCreationVector_norm_sq u hu p hp g] at hn
  nlinarith [norm_nonneg
    (embedding u hu (exponentialCreation p g) - orthogonalCreationVector u p g)]

theorem exponentialCreation_split (u : Sector 1) (hu : ‖u‖ = 1)
    (p g : Sector 1) :
    exponentialCreation p g =
      parallel u p • exponentialCreation u g +
        exponentialCreation (perpendicular u p) g := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp [exponentialCreation]
  | succ n =>
      simp only [exponentialCreation, creation_apply_succ, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, perpendicular]
      have hsplit : parallel u p • u + (p - parallel u p • u) = p := by module
      conv_lhs => rw [← hsplit]
      rw [NativePhotonCanonicalRelation.createSector_add_source,
        ContinuousLinearMap.add_apply,
        NativePhotonCanonicalRelation.createSector_smul_source,
        ContinuousLinearMap.smul_apply]

theorem embedding_exponentialCreation_general
    (u : Sector 1) (hu : ‖u‖ = 1) (p g : Sector 1) :
    embedding u hu (exponentialCreation p g) =
      parallel u p • raisedVector u g +
        orthogonalCreationVector u (perpendicular u p) g := by
  rw [exponentialCreation_split u hu, map_add, map_smul,
    embedding_creation_exponential u hu]
  rw [embedding_orthogonalCreation_exponential u hu (perpendicular u p)
    (perpendicular_orthogonal u hu p) g]

theorem embedding_number_exponential
    (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    embedding u hu
      (numberOperator ⟨exponentialVector g, exponentialVector_mem_numberOperator g⟩) =
      parallel u g • raisedVector u g +
        orthogonalCreationVector u (perpendicular u g) g := by
  rw [numberOperator_exponential]
  exact embedding_exponentialCreation_general u hu g g

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianNumberCore
end
