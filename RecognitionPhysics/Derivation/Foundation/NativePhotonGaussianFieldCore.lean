import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianMoments

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianFieldCore

open MeasureTheory NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonExponentialVector NativePhotonExponentialEigenvector
open NativePhotonCanonicalDomains NativePhotonGaussianEmbedding NativePhotonGaussianMoments
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst
open GaussianExponentialKernel NativePhotonExponentialGram NativePhotonFiniteWeyl
open NativePhotonExponentialTotality
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def raisedSplit (u g : Sector 1) (x : ℝ) : Carrier :=
  raisedExponential (parallel u g) x • exponentialVector (perpendicular u g)

theorem raisedSplit_memLp (u g : Sector 1) : MemLp (raisedSplit u g) 2 standardGaussian := by
  apply (raisedExponential_memLp (parallel u g)).of_le_mul
    ((raisedExponential_memLp (parallel u g)).aestronglyMeasurable.smul_const _)
    (c := ‖exponentialVector (perpendicular u g)‖)
  exact Filter.Eventually.of_forall fun x => by
    simp only [norm_smul, mul_comm, le_refl]

def raisedVector (u g : Sector 1) : GaussianCarrier :=
  (raisedSplit_memLp u g).toLp (raisedSplit u g)

theorem raisedVector_ae (u g : Sector 1) :
    raisedVector u g =ᵐ[standardGaussian] raisedSplit u g :=
  (raisedSplit_memLp u g).coeFn_toLp

theorem split_raised_inner (u : Sector 1) (hu : ‖u‖ = 1) (h g : Sector 1) :
    inner ℂ (splitVector u h) (raisedVector u g) =
      starRingEnd ℂ (parallel u h) * inner ℂ (exponentialVector h) (exponentialVector g) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℂ (gaussianExponential (parallel u h) x)
        (raisedExponential (parallel u g) x) *
          Complex.exp (inner ℂ (perpendicular u h) (perpendicular u g))
        ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [splitVector_ae u h, raisedVector_ae u g] with x hh hg
      rw [hh, hg]
      simp only [splitExponential, raisedSplit, inner_smul_left, inner_smul_right,
        exponentialVector_inner, RCLike.inner_apply']
      ring
    _ = _ := by
      rw [integral_mul_const, raisedExponential_inner_integral, mul_assoc,
        ← Complex.exp_add, split_inner u hu, exponentialVector_inner]

theorem raisedVector_inner_self (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    inner ℂ (raisedVector u g) (raisedVector u g) =
      (1 + starRingEnd ℂ (parallel u g) * parallel u g) *
        inner ℂ (exponentialVector g) (exponentialVector g) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℂ (raisedExponential (parallel u g) x)
        (raisedExponential (parallel u g) x) *
          Complex.exp (inner ℂ (perpendicular u g) (perpendicular u g))
        ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [raisedVector_ae u g] with x hg
      rw [hg]
      simp only [raisedSplit, inner_smul_left, inner_smul_right,
        exponentialVector_inner, RCLike.inner_apply']
      ring
    _ = _ := by
      rw [integral_mul_const, raisedExponential_gram, mul_assoc,
        ← Complex.exp_add, split_inner u hu, exponentialVector_inner]

theorem raisedVector_norm_sq (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    ‖raisedVector u g‖ ^ 2 = (1 + ‖parallel u g‖ ^ 2) * ‖exponentialVector g‖ ^ 2 := by
  have h := raisedVector_inner_self u hu g
  have ha : starRingEnd ℂ (parallel u g) * parallel u g = (‖parallel u g‖ : ℂ) ^ 2 := by
    simpa only [RCLike.inner_apply'] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (parallel u g))
  rw [ha] at h
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  exact_mod_cast h

def exponentialCreation (u g : Sector 1) : Carrier :=
  creation u ⟨exponentialVector g, exponentialVector_mem_creation g u⟩

theorem exponentialCreation_pairing (u h g : Sector 1) :
    inner ℂ (exponentialVector h) (exponentialCreation u g) =
      starRingEnd ℂ (parallel u h) * inner ℂ (exponentialVector h) (exponentialVector g) := by
  have hp := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n u)
    ⟨exponentialVector g, exponentialVector_mem_creation g u⟩
    ⟨exponentialVector h, exponentialVector_mem_annihilation h u⟩
  change inner ℂ (exponentialCreation u g) (exponentialVector h) =
    inner ℂ (exponentialVector g)
      (annihilation u ⟨exponentialVector h, exponentialVector_mem_annihilation h u⟩) at hp
  have hc := congrArg (starRingEnd ℂ) hp
  simp only [inner_conj_symm] at hc
  rw [hc, annihilation_exponentialVector, inner_smul_left]
  rfl

theorem exponentialCreation_norm_sq (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    ‖exponentialCreation u g‖ ^ 2 =
      (1 + ‖parallel u g‖ ^ 2) * ‖exponentialVector g‖ ^ 2 := by
  rw [exponentialCreation, creation_norm_sq_eq u (exponentialVector g)
    (exponentialVector_mem_creation g u) (exponentialVector_mem_annihilation g u),
    hu, annihilation_exponentialVector, norm_smul, mul_pow]
  unfold parallel
  ring

theorem embedding_pairing_of_exponentials (u : Sector 1) (hu : ‖u‖ = 1)
    (χ : GaussianCarrier) (η : Carrier)
    (h : ∀ g : Sector 1, inner ℂ (embedding u hu (exponentialVector g)) χ =
      inner ℂ (exponentialVector g) η) (ψ : Carrier) :
    inner ℂ (embedding u hu ψ) χ = inner ℂ ψ η := by
  let L : Carrier →L[ℂ] GaussianCarrier := (embedding u hu).toContinuousLinearMap
  have hL (g : Sector 1) : inner ℂ (L (exponentialVector g)) χ =
      inner ℂ (exponentialVector g) η := h g
  have hs : ∀ x : exponentialSpan,
      inner ℂ (embedding u hu (x : Carrier)) χ = inner ℂ (x : Carrier) η := by
    intro x
    rcases x with ⟨x, a, rfl⟩
    change inner ℂ (L (synthesis a)) χ = inner ℂ (synthesis a) η
    simp only [synthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum L, map_smul L, sum_inner, inner_smul_left, hL]
  have he : (fun ψ : Carrier => inner ℂ (embedding u hu ψ) χ) =
      fun ψ : Carrier => inner ℂ ψ η := by
    apply exponentialSpan_subtype_dense.equalizer
      ((embedding u hu).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext x
    exact hs x
  exact congrFun he ψ

theorem embedding_creation_exponential (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    embedding u hu (exponentialCreation u g) = raisedVector u g := by
  have hp := embedding_pairing_of_exponentials u hu (raisedVector u g)
    (exponentialCreation u g) (fun h => by
      rw [embedding_exponential, split_raised_inner u hu, exponentialCreation_pairing])
    (exponentialCreation u g)
  have hr : RCLike.re (inner ℂ (embedding u hu (exponentialCreation u g)) (raisedVector u g)) =
      ‖exponentialCreation u g‖ ^ 2 := by
    rw [hp, inner_self_eq_norm_sq]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hn := norm_sub_sq (𝕜 := ℂ) (embedding u hu (exponentialCreation u g))
    (raisedVector u g)
  rw [(embedding u hu).norm_map, hr, exponentialCreation_norm_sq u hu,
    raisedVector_norm_sq u hu] at hn
  nlinarith [norm_nonneg (embedding u hu (exponentialCreation u g) - raisedVector u g)]

theorem embedding_field_exponential (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    embedding u hu (exponentialCreation u g +
      annihilation u ⟨exponentialVector g, exponentialVector_mem_annihilation g u⟩)
      =ᵐ[standardGaussian] fun x => (x : ℂ) • embedding u hu (exponentialVector g) x := by
  rw [annihilation_exponentialVector, map_add, map_smul, embedding_creation_exponential,
    embedding_exponential]
  filter_upwards [raisedVector_ae u g, splitVector_ae u g,
    Lp.coeFn_add (raisedVector u g) (parallel u g • splitVector u g),
    Lp.coeFn_smul (parallel u g) (splitVector u g)] with x hr hs ha hm
  change (raisedVector u g + parallel u g • splitVector u g) x = _
  rw [ha, Pi.add_apply, hm, Pi.smul_apply, hr, hs]
  simp only [raisedSplit, raisedExponential, splitExponential, smul_smul, ← add_smul]
  congr 1
  ring

theorem exponentialCreation_normalized (g : Sector 1) (hg : g ≠ 0) (h : Sector 1) :
    exponentialCreation g h = (‖g‖ : ℂ) • exponentialCreation (normalized g) h := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp [exponentialCreation]
  | succ n =>
      change createSector n g (exponentialVector h n) =
        (‖g‖ : ℂ) • createSector n (normalized g) (exponentialVector h n)
      have he : createSector n g = (‖g‖ : ℂ) • createSector n (normalized g) := by
        conv_lhs => rw [← recover_normalized g hg]
        exact NativePhotonCanonicalRelation.createSector_smul_source n _ _
      exact congrArg (fun T : Sector n →L[ℂ] Sector (n + 1) => T (exponentialVector h n)) he

theorem annihilation_exponential_normalized (g : Sector 1) (hg : g ≠ 0) (h : Sector 1) :
    annihilation g ⟨exponentialVector h, exponentialVector_mem_annihilation h g⟩ =
      (‖g‖ : ℂ) • annihilation (normalized g)
        ⟨exponentialVector h, exponentialVector_mem_annihilation h (normalized g)⟩ := by
  rw [annihilation_exponentialVector, annihilation_exponentialVector, smul_smul]
  congr 1
  conv_lhs => rw [← recover_normalized g hg]
  rw [inner_smul_left, Complex.conj_ofReal]

theorem sourceEmbedding_field_exponential (g : Sector 1) (hg : g ≠ 0) (h : Sector 1) :
    sourceEmbedding g hg (exponentialCreation g h +
      annihilation g ⟨exponentialVector h, exponentialVector_mem_annihilation h g⟩)
      =ᵐ[standardGaussian] fun x => ((‖g‖ : ℂ) * x) •
        sourceEmbedding g hg (exponentialVector h) x := by
  have hf := embedding_field_exponential (normalized g) (normalized_norm g hg) h
  rw [exponentialCreation_normalized g hg, annihilation_exponential_normalized g hg,
    ← smul_add, map_smul]
  filter_upwards [hf, Lp.coeFn_smul (‖g‖ : ℂ)
    (sourceEmbedding g hg (exponentialCreation (normalized g) h +
      annihilation (normalized g)
        ⟨exponentialVector h, exponentialVector_mem_annihilation h (normalized g)⟩))]
      with x hf hs
  rw [hs, Pi.smul_apply]
  change (‖g‖ : ℂ) • embedding (normalized g) (normalized_norm g hg)
    (exponentialCreation (normalized g) h + annihilation (normalized g)
      ⟨exponentialVector h, exponentialVector_mem_annihilation h (normalized g)⟩) x = _
  rw [hf, smul_smul]
  rfl

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianFieldCore
