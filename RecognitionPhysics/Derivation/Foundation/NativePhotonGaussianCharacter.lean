import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianEmbedding
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianCharacter

open MeasureTheory NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonGaussianEmbedding
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst
open GaussianExponentialKernel NativePhotonFiniteWeyl NativePhotonExponentialTotality
open scoped InnerProductSpace ENNReal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem parallel_add_smul (u : Sector 1) (hu : ‖u‖ = 1) (g : Sector 1) (c : ℂ) :
    parallel u (g + c • u) = parallel u g + c := by
  simp only [parallel, inner_add_right, inner_smul_right, inner_unit u hu, mul_one]

theorem perpendicular_add_smul (u : Sector 1) (hu : ‖u‖ = 1)
    (g : Sector 1) (c : ℂ) : perpendicular u (g + c • u) = perpendicular u g := by
  simp only [perpendicular, parallel_add_smul u hu, add_smul]
  abel

def direction (u : Sector 1) (t : ℝ) : Sector 1 := (Complex.I * (t : ℂ)) • u

theorem direction_amplitude (u : Sector 1) (hu : ‖u‖ = 1) (t : ℝ) (g : Sector 1) :
    amplitude (direction u t) g =
      Complex.exp (-(t : ℂ) ^ 2 / 2 + Complex.I * (t : ℂ) * parallel u g) := by
  unfold amplitude direction parallel
  simp only [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I,
    Complex.conj_ofReal, inner_unit u hu]
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

def character (t x : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

theorem character_norm (t x : ℝ) : ‖character t x‖ = 1 := by
  simp [character, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem character_continuous (t : ℝ) : Continuous (character t) := by
  unfold character
  fun_prop

def characterMultiplier (t : ℝ) : GaussianCarrier →L[ℂ] GaussianCarrier :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Carrier →L[ℂ] Carrier).holderL
    standardGaussian ∞ 2 2
    ((memLp_top_of_bound (character_continuous t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => (character_norm t x).le))).toLp (character t))

theorem characterMultiplier_ae (t : ℝ) (ψ : GaussianCarrier) :
    characterMultiplier t ψ =ᵐ[standardGaussian] fun x => character t x • ψ x := by
  let hm := (character_continuous t).aestronglyMeasurable (μ := standardGaussian)
  let hb : ∀ᵐ x ∂standardGaussian, ‖character t x‖ ≤ 1 :=
    Filter.Eventually.of_forall (fun x => (character_norm t x).le)
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Carrier →L[ℂ] Carrier).coeFn_holder
    (r := 2) ((memLp_top_of_bound hm 1 hb).toLp (character t)) ψ,
    (memLp_top_of_bound hm 1 hb).coeFn_toLp] with x hx hy
  simpa only [characterMultiplier, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply, hy] using hx

theorem splitExponential_character (u : Sector 1) (hu : ‖u‖ = 1)
    (t x : ℝ) (g : Sector 1) :
    character t x • splitExponential u g x =
      amplitude (direction u t) g • splitExponential u (g + direction u t) x := by
  simp only [splitExponential, direction, parallel_add_smul u hu,
    perpendicular_add_smul u hu, smul_smul]
  rw [show character t x * gaussianExponential (parallel u g) x =
      Complex.exp (-(t : ℂ) ^ 2 / 2 + Complex.I * (t : ℂ) * parallel u g) *
        gaussianExponential (parallel u g + Complex.I * (t : ℂ)) x from
      gaussianExponential_character (parallel u g) t x]
  rw [← direction_amplitude u hu]
  rfl

theorem characterMultiplier_split (u : Sector 1) (hu : ‖u‖ = 1)
    (t : ℝ) (g : Sector 1) :
    characterMultiplier t (splitVector u g) =
      amplitude (direction u t) g • splitVector u (g + direction u t) := by
  apply Lp.ext
  filter_upwards [characterMultiplier_ae t (splitVector u g), splitVector_ae u g,
    splitVector_ae u (g + direction u t),
    Lp.coeFn_smul (amplitude (direction u t) g) (splitVector u (g + direction u t))]
    with x hc hg hh hs
  rw [hc, hg, hs, Pi.smul_apply, hh]
  exact splitExponential_character u hu t x g

theorem embedding_weyl_exponential (u : Sector 1) (hu : ‖u‖ = 1)
    (t : ℝ) (g : Sector 1) :
    embedding u hu (fullWeyl (direction u t) (exponentialVector g)) =
      characterMultiplier t (embedding u hu (exponentialVector g)) := by
  rw [fullWeyl_generator, map_smul, embedding_exponential, embedding_exponential,
    characterMultiplier_split u hu]

theorem embedding_weyl (u : Sector 1) (hu : ‖u‖ = 1) (t : ℝ) (ψ : Carrier) :
    embedding u hu (fullWeyl (direction u t) ψ) =
      characterMultiplier t (embedding u hu ψ) := by
  have hs : ∀ x : exponentialSpan,
      embedding u hu (fullWeyl (direction u t) (x : Carrier)) =
        characterMultiplier t (embedding u hu (x : Carrier)) := by
    intro x
    rcases x with ⟨x, a, rfl⟩
    change embedding u hu (fullWeyl (direction u t) (synthesis a)) = _
    simp only [synthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, embedding_weyl_exponential u hu]
  have h : (fun ψ : Carrier => embedding u hu (fullWeyl (direction u t) ψ)) =
      (fun ψ : Carrier => characterMultiplier t (embedding u hu ψ)) := by
    apply exponentialSpan_subtype_dense.equalizer
      ((embedding u hu).continuous.comp (fullWeyl (direction u t)).continuous)
      ((characterMultiplier t).continuous.comp (embedding u hu).continuous)
    funext x
    change embedding u hu (fullWeyl (direction u t) (x : Carrier)) =
      characterMultiplier t (embedding u hu (x : Carrier))
    exact hs x
  exact congrFun h ψ

theorem character_preserves_range (u : Sector 1) (hu : ‖u‖ = 1) (t : ℝ)
    (ψ : GaussianCarrier) (hψ : ψ ∈ Set.range (embedding u hu)) :
    characterMultiplier t ψ ∈ Set.range (embedding u hu) := by
  rcases hψ with ⟨φ, rfl⟩
  exact ⟨fullWeyl (direction u t) φ, embedding_weyl u hu t φ⟩

theorem direction_normalized (g : Sector 1) (hg : g ≠ 0) (t : ℝ) :
    direction (normalized g) (t * ‖g‖) = direction g t := by
  unfold direction
  rw [Complex.ofReal_mul, ← mul_assoc, ← smul_smul, recover_normalized g hg]

theorem sourceEmbedding_weyl (g : Sector 1) (hg : g ≠ 0) (t : ℝ) (ψ : Carrier) :
    sourceEmbedding g hg (fullWeyl (direction g t) ψ) =
      characterMultiplier (t * ‖g‖) (sourceEmbedding g hg ψ) := by
  simpa only [sourceEmbedding, direction_normalized g hg] using
    embedding_weyl (normalized g) (normalized_norm g hg) (t * ‖g‖) ψ

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianCharacter
