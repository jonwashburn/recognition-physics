import RecognitionPhysics.Derivation.Foundation.NativePhotonRawPhaseWork
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSourceConjugacy

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance

open MeasureTheory NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonGaussianEmbedding NativePhotonGaussianCharacter
open NativePhotonCharacterUniqueness NativePhotonRawOnFree NativePhotonRawPhaseWork
open NativePhotonWeylSourceConjugacy NativePhotonWeightedInsertion
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst
open GaussianExponentialKernel NativePhotonFiniteWeyl
open NativePhotonExponentialTotality
open scoped InnerProductSpace ENNReal ComplexConjugate

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def coordinateShift (u z : Sector 1) : ℝ := 2 * (inner ℂ u z).re

theorem character_cocycle (u z : Sector 1) (t : ℝ) :
    cocycle (direction u t) z =
      character t (coordinateShift u z) * cocycle z (direction u t) := by
  unfold cocycle character direction coordinateShift
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  have hr : (inner ℂ z u).re = (inner ℂ u z).re := inner_re_symm (𝕜 := ℂ) z u
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
    zero_add, add_zero, neg_zero, neg_mul, Complex.neg_re] at *
  rw [hr]
  push_cast
  ring

theorem weyl_character_transport (u z : Sector 1) (t : ℝ) (ψ : Carrier) :
    fullWeyl (direction u t) (fullWeyl z ψ) =
      character t (coordinateShift u z) • fullWeyl z (fullWeyl (direction u t) ψ) := by
  rw [fullWeyl_comp, fullWeyl_comp, smul_smul, character_cocycle, add_comm z]

def spectralMeasure (u : Sector 1) (hu : ‖u‖ = 1) (ψ : Carrier) : Measure ℝ :=
  standardGaussian.withDensity (fun x => ENNReal.ofReal (‖embedding u hu ψ x‖ ^ 2))

theorem spectral_density_integrable (u : Sector 1) (hu : ‖u‖ = 1) (ψ : Carrier) :
    Integrable (fun x => ‖embedding u hu ψ x‖ ^ 2) standardGaussian := by
  exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (embedding u hu ψ))).mp (Lp.memLp (embedding u hu ψ))

instance spectralMeasure_finite (u : Sector 1) (hu : ‖u‖ = 1) (ψ : Carrier) :
    IsFiniteMeasure (spectralMeasure u hu ψ) :=
  isFiniteMeasure_withDensity_ofReal (spectral_density_integrable u hu ψ).2

theorem spectralMeasure_character (u : Sector 1) (hu : ‖u‖ = 1)
    (ψ : Carrier) (t : ℝ) :
    charFun (spectralMeasure u hu ψ) t = inner ℂ ψ (fullWeyl (direction u t) ψ) := by
  rw [spectralMeasure, charFun_withDensity_ofReal (spectral_density_integrable u hu ψ),
    ← (embedding u hu).inner_map_map, embedding_weyl, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [characterMultiplier_ae t (embedding u hu ψ)] with x hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, max_eq_left (sq_nonneg _)]
  simp only [Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]

theorem spectralMeasure_weyl (u : Sector 1) (hu : ‖u‖ = 1)
    (z : Sector 1) (ψ : Carrier) :
    spectralMeasure u hu (fullWeyl z ψ) =
      (spectralMeasure u hu ψ).map (fun x => x + coordinateShift u z) := by
  apply Measure.ext_of_charFun
  funext t
  rw [spectralMeasure_character, weyl_character_transport, inner_smul_right,
    (fullWeyl z).inner_map_map, charFun_map_add_const, spectralMeasure_character]
  rw [mul_comm]
  congr 1
  unfold character
  congr 1
  simp only [real_inner_comm, inner_self_eq_norm_sq_to_K]
  simp only [real_inner_comm, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring

theorem spectral_integral_weyl (u : Sector 1) (hu : ‖u‖ = 1)
    (z : Sector 1) (ψ : Carrier) (f : ℝ → ℂ) (hf : Continuous f) :
    ∫ x, f x ∂spectralMeasure u hu (fullWeyl z ψ) =
      ∫ x, f (x + coordinateShift u z) ∂spectralMeasure u hu ψ := by
  rw [spectralMeasure_weyl, integral_map (by fun_prop) hf.aestronglyMeasurable]

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance
