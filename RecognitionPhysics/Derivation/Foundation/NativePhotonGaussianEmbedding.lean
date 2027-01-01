import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianEmbedding

open MeasureTheory
open NativePhotonPhysicalField NativePhotonExponentialVector
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst
open GaussianExponentialKernel NativePhotonExponentialGram
open NativePhotonFiniteWeyl NativePhotonExponentialTotality
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

abbrev GaussianCarrier := Lp Carrier 2 standardGaussian

def parallel (u g : Sector 1) : ℂ := inner ℂ u g

def perpendicular (u g : Sector 1) : Sector 1 := g - parallel u g • u

theorem inner_unit (u : Sector 1) (hu : ‖u‖ = 1) : inner ℂ u u = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]
  norm_num

theorem perpendicular_orthogonal (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    inner ℂ u (perpendicular u g) = 0 := by
  simp only [perpendicular, inner_sub_right, inner_smul_right, inner_unit u hu,
    mul_one, parallel, sub_self]

theorem split_inner (u : Sector 1) (hu : ‖u‖ = 1) (g h : Sector 1) :
    starRingEnd ℂ (parallel u g) * parallel u h +
      inner ℂ (perpendicular u g) (perpendicular u h) = inner ℂ g h := by
  simp only [perpendicular, parallel, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_unit u hu, mul_one]
  rw [← inner_conj_symm g u]
  ring

def splitExponential (u g : Sector 1) (x : ℝ) : Carrier :=
  gaussianExponential (parallel u g) x • exponentialVector (perpendicular u g)

theorem splitExponential_memLp (u g : Sector 1) :
    MemLp (splitExponential u g) 2 standardGaussian := by
  apply (gaussianExponential_memLp (parallel u g)).of_le_mul
    ((gaussianExponential_memLp (parallel u g)).aestronglyMeasurable.smul_const _)
    (c := ‖exponentialVector (perpendicular u g)‖)
  exact Filter.Eventually.of_forall fun x => by
    simp only [norm_smul, mul_comm, le_refl]

def splitVector (u g : Sector 1) : GaussianCarrier :=
  (splitExponential_memLp u g).toLp (splitExponential u g)

theorem splitVector_ae (u g : Sector 1) :
    splitVector u g =ᵐ[standardGaussian] splitExponential u g :=
  (splitExponential_memLp u g).coeFn_toLp

theorem splitExponential_inner (u g h : Sector 1) (x : ℝ) :
    inner ℂ (splitExponential u g x) (splitExponential u h x) =
      inner ℂ (gaussianExponential (parallel u g) x)
        (gaussianExponential (parallel u h) x) *
      Complex.exp (inner ℂ (perpendicular u g) (perpendicular u h)) := by
  simp only [splitExponential, inner_smul_left, inner_smul_right,
    exponentialVector_inner, RCLike.inner_apply']
  ring

theorem splitVector_inner (u : Sector 1) (hu : ‖u‖ = 1) (g h : Sector 1) :
    inner ℂ (splitVector u g) (splitVector u h) =
      inner ℂ (exponentialVector g) (exponentialVector h) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℂ (splitExponential u g x) (splitExponential u h x)
        ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [splitVector_ae u g, splitVector_ae u h] with x hg hh
      rw [hg, hh]
    _ = Complex.exp (starRingEnd ℂ (parallel u g) * parallel u h) *
        Complex.exp (inner ℂ (perpendicular u g) (perpendicular u h)) := by
      simp_rw [splitExponential_inner]
      rw [integral_mul_const, gaussianExponential_inner_integral]
    _ = _ := by
      rw [← Complex.exp_add, split_inner u hu, exponentialVector_inner]

def splitSynthesis (u : Sector 1) : Coefficients →ₗ[ℂ] GaussianCarrier :=
  Finsupp.linearCombination ℂ (splitVector u)

theorem splitSynthesis_inner (u : Sector 1) (hu : ‖u‖ = 1) (a b : Coefficients) :
    inner ℂ (splitSynthesis u a) (splitSynthesis u b) =
      inner ℂ (synthesis a) (synthesis b) := by
  simp only [splitSynthesis, synthesis, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, splitVector_inner u hu]

theorem synthesis_ker_le_split (u : Sector 1) (hu : ‖u‖ = 1) :
    LinearMap.ker synthesis ≤ LinearMap.ker (splitSynthesis u) := by
  intro a ha
  change synthesis a = 0 at ha
  change splitSynthesis u a = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [splitSynthesis_inner u hu, ha, inner_zero_left]

def spanEmbeddingLinear (u : Sector 1) (hu : ‖u‖ = 1) :
    exponentialSpan →ₗ[ℂ] GaussianCarrier :=
  ((LinearMap.ker synthesis).liftQ (splitSynthesis u) (synthesis_ker_le_split u hu)).comp
    synthesis.quotKerEquivRange.symm.toLinearMap

theorem spanEmbedding_synthesis (u : Sector 1) (hu : ‖u‖ = 1) (a : Coefficients) :
    spanEmbeddingLinear u hu ⟨synthesis a, ⟨a, rfl⟩⟩ = splitSynthesis u a := by
  change (LinearMap.ker synthesis).liftQ (splitSynthesis u) (synthesis_ker_le_split u hu)
    (synthesis.quotKerEquivRange.symm ⟨synthesis a, ⟨a, rfl⟩⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem spanEmbedding_inner (u : Sector 1) (hu : ‖u‖ = 1) (x y : exponentialSpan) :
    inner ℂ (spanEmbeddingLinear u hu x) (spanEmbeddingLinear u hu y) = inner ℂ x y := by
  rcases x with ⟨x, a, rfl⟩
  rcases y with ⟨y, b, rfl⟩
  change inner ℂ (spanEmbeddingLinear u hu ⟨synthesis a, _⟩)
    (spanEmbeddingLinear u hu ⟨synthesis b, _⟩) = inner ℂ (synthesis a) (synthesis b)
  rw [spanEmbedding_synthesis, spanEmbedding_synthesis, splitSynthesis_inner u hu]

def spanEmbedding (u : Sector 1) (hu : ‖u‖ = 1) :
    exponentialSpan →ₗᵢ[ℂ] GaussianCarrier where
  __ := spanEmbeddingLinear u hu
  norm_map' x := by
    have h := spanEmbedding_inner u hu x x
    simp only [inner_self_eq_norm_sq_to_K] at h
    have hs : ‖spanEmbeddingLinear u hu x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (spanEmbeddingLinear u hu x), norm_nonneg x]

def embeddingCLM (u : Sector 1) (hu : ‖u‖ = 1) : Carrier →L[ℂ] GaussianCarrier :=
  (spanEmbedding u hu).toContinuousLinearMap.extend exponentialSpan.subtypeL

theorem embeddingCLM_span (u : Sector 1) (hu : ‖u‖ = 1) (x : exponentialSpan) :
    embeddingCLM u hu (x : Carrier) = spanEmbedding u hu x := by
  exact ContinuousLinearMap.extend_eq (spanEmbedding u hu).toContinuousLinearMap
    (e := exponentialSpan.subtypeL) exponentialSpan_subtype_dense
    (show IsUniformInducing (fun y : exponentialSpan => (y : Carrier)) from
      isometry_subtype_coe.isUniformInducing) x

theorem embeddingCLM_norm (u : Sector 1) (hu : ‖u‖ = 1) (ψ : Carrier) :
    ‖embeddingCLM u hu ψ‖ = ‖ψ‖ := by
  have h : (fun ψ : Carrier => ‖embeddingCLM u hu ψ‖) = fun ψ => ‖ψ‖ := by
    apply exponentialSpan_subtype_dense.equalizer
      (embeddingCLM u hu).continuous.norm continuous_norm
    funext x
    change ‖embeddingCLM u hu (x : Carrier)‖ = ‖(x : Carrier)‖
    rw [embeddingCLM_span, (spanEmbedding u hu).norm_map]
    rfl
  exact congrFun h ψ

def embedding (u : Sector 1) (hu : ‖u‖ = 1) : Carrier →ₗᵢ[ℂ] GaussianCarrier where
  __ := (embeddingCLM u hu).toLinearMap
  norm_map' := embeddingCLM_norm u hu

theorem embedding_exponential (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) :
    embedding u hu (exponentialVector g) = splitVector u g := by
  change embeddingCLM u hu (exponentialVector g) = _
  have hx : spanVector g =
      ⟨synthesis (Finsupp.single g 1), ⟨Finsupp.single g 1, rfl⟩⟩ := by
    apply Subtype.ext
    simp only [spanVector, synthesis, Finsupp.linearCombination_single, one_smul]
  change embeddingCLM u hu ((spanVector g : exponentialSpan) : Carrier) = _
  rw [embeddingCLM_span]
  change spanEmbeddingLinear u hu (spanVector g) = _
  rw [hx, spanEmbedding_synthesis]
  simp only [splitSynthesis, Finsupp.linearCombination_single]
  exact one_smul ℂ (splitVector u g)

def normalized (g : Sector 1) : Sector 1 := ((‖g‖ : ℂ)⁻¹) • g

theorem normalized_norm (g : Sector 1) (hg : g ≠ 0) : ‖normalized g‖ = 1 := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  simp only [normalized, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg g)]
  exact inv_mul_cancel₀ hn

theorem recover_normalized (g : Sector 1) (hg : g ≠ 0) :
    (‖g‖ : ℂ) • normalized g = g := by
  have hn : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
  simp only [normalized, smul_smul, mul_inv_cancel₀ hn, one_smul]

def sourceEmbedding (g : Sector 1) (hg : g ≠ 0) : Carrier →ₗᵢ[ℂ] GaussianCarrier :=
  embedding (normalized g) (normalized_norm g hg)

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianEmbedding
