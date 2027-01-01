import RecognitionPhysics.Derivation.Foundation.NativePhotonCharacterUniqueness
import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianFieldTargets
import RecognitionPhysics.Derivation.Foundation.NativeRawContactMultiplier
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianRange

open MeasureTheory NativePhotonPhysicalField NativePhotonGaussianEmbedding
open NativePhotonGaussianCharacter NativePhotonCharacterUniqueness
open NativePhotonGaussianFieldTargets NativeRawContactMultiplier
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped InnerProductSpace ENNReal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def nativeRange (u : Sector 1) (hu : ‖u‖ = 1) : Submodule ℂ GaussianCarrier :=
  LinearMap.range (embedding u hu).toLinearMap

theorem nativeRange_closed (u : Sector 1) (hu : ‖u‖ = 1) :
    IsClosed (nativeRange u hu : Set GaussianCarrier) :=
  (embedding u hu).isometry.isClosedEmbedding.isClosed_range

theorem orthogonal_pointwise (u : Sector 1) (hu : ‖u‖ = 1)
    (ζ : GaussianCarrier) (hζ : ζ ∈ (nativeRange u hu)ᗮ) (ψ : Carrier) :
    (fun x => inner ℂ (ζ x) (embedding u hu ψ x)) =ᵐ[standardGaussian] 0 := by
  apply complex_ae_zero_of_character_integrals (L2.integrable_inner ζ (embedding u hu ψ))
  intro t
  have hc : inner ℂ ζ (characterMultiplier t (embedding u hu ψ)) = 0 :=
    ((nativeRange u hu).mem_orthogonal' ζ).mp hζ _
      (character_preserves_range u hu t _ ⟨ψ, rfl⟩)
  rw [L2.inner_def] at hc
  calc
    _ = ∫ x, inner ℂ (ζ x) (characterMultiplier t (embedding u hu ψ) x)
        ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [characterMultiplier_ae t (embedding u hu ψ)] with x hx
      rw [hx, inner_smul_right]
    _ = 0 := hc

theorem multiplier_preserves_range (u : Sector 1) (hu : ‖u‖ = 1)
    (w : ℝ → ℂ) (ψ : Carrier) (η : GaussianCarrier)
    (hη : η =ᵐ[standardGaussian] fun x => w x • embedding u hu ψ x) :
    η ∈ nativeRange u hu := by
  have ho : η ∈ (nativeRange u hu)ᗮᗮ := by
    apply ((nativeRange u hu)ᗮ.mem_orthogonal η).mpr
    intro ζ hζ
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [orthogonal_pointwise u hu ζ hζ ψ, hη] with x hx hy
    simp only [hy, inner_smul_right, hx, Pi.zero_apply, mul_zero]
  rw [Submodule.orthogonal_orthogonal_eq_closure,
    (nativeRange_closed u hu).submodule_topologicalClosure_eq] at ho
  exact ho

theorem raw_memLp (u : Sector 1) (hu : ‖u‖ = 1) (ell scale : ℝ) (ψ : Carrier)
    (hc : MemLp (fun x : ℝ => (x : ℂ) • embedding u hu ψ x) 2 standardGaussian) :
    MemLp (fun x : ℝ => (rawF (ell + scale * x) : ℂ) • embedding u hu ψ x)
      2 standardGaussian := by
  have hs : MemLp (fun x : ℝ => ((scale * x : ℝ) : ℂ) • embedding u hu ψ x)
      2 standardGaussian := by
    simpa only [Pi.smul_def, Complex.ofReal_mul, smul_smul] using hc.const_smul (scale : ℂ)
  have hm : AEStronglyMeasurable (fun x : ℝ => rawF (ell + scale * x))
      standardGaussian :=
    (rawF_lipschitz.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  apply (hs.norm.add ((Lp.memLp (embedding u hu ψ)).norm.const_mul (rawF ell))).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).smul
      (Lp.aestronglyMeasurable _))
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.add_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (rawF_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right (rawF_shift_bound ell (scale * x))
      (norm_nonneg (embedding u hu ψ x))]

theorem rawRangeInvariant (u : Sector 1) (hu : ‖u‖ = 1) : RawRangeInvariant u hu := by
  intro ell scale ψ hc
  let hm := raw_memLp u hu ell scale ψ hc
  let η : GaussianCarrier := hm.toLp _
  have hη : η =ᵐ[standardGaussian] fun x =>
      (rawF (ell + scale * x) : ℂ) • embedding u hu ψ x := hm.coeFn_toLp
  rcases multiplier_preserves_range u hu _ ψ η hη with ⟨φ, hφ⟩
  exact ⟨φ, hφ ▸ hη⟩

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianRange
