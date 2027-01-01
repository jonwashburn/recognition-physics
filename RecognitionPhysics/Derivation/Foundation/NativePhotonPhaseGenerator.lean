import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianPhysicalField
import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianCharacter
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPhaseGenerator

open Filter MeasureTheory NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonGaussianEmbedding NativePhotonGaussianCharacter
open NativePhotonGaussianPhysicalField NativePhotonWeightedFieldHamiltonian
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst
open NativePhotonFiniteWeyl NativePhotonExponentialTotality GaussianExponentialKernel
open scoped Topology InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ GaussianCarrier := inferInstance
local instance : NormedSpace ℝ Carrier := NormedSpace.restrictScalars ℝ ℂ Carrier
local instance : NormedSpace ℝ GaussianCarrier := NormedSpace.restrictScalars ℝ ℂ GaussianCarrier
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℝ GaussianCarrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℝ Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : Module ℝ Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ GaussianCarrier := inferInstance

def characterRemainder (t y : ℝ) : ℂ :=
  (t : ℂ)⁻¹ * (Complex.exp (Complex.I * (t * y : ℝ)) - 1) - Complex.I * y

theorem character_hasDerivAt (y : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t * y : ℝ)))
      (Complex.I * y) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const y).ofReal_comp.const_mul
    Complex.I).cexp

theorem characterRemainder_tendsto (y : ℝ) :
    Tendsto (fun t => characterRemainder t y) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have ht := (character_hasDerivAt y).tendsto_slope_zero.sub_const (Complex.I * y)
  simpa [characterRemainder, Complex.real_smul] using ht

theorem characterRemainder_bound (t y : ℝ) :
    ‖characterRemainder t y‖ ≤ 2 * ‖y‖ := by
  have he : ‖Complex.exp (Complex.I * (t * y : ℝ)) - 1‖ ≤ ‖t * y‖ :=
    Real.norm_exp_I_mul_ofReal_sub_one_le
  by_cases ht : t = 0
  · subst t
    simp only [characterRemainder, Complex.ofReal_zero, inv_zero, zero_mul,
      zero_sub, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, one_mul]
    nlinarith [norm_nonneg y]
  · calc
      ‖characterRemainder t y‖ ≤
          ‖(t : ℂ)⁻¹ * (Complex.exp (Complex.I * (t * y : ℝ)) - 1)‖ +
            ‖Complex.I * y‖ := norm_sub_le _ _
      _ = ‖t‖⁻¹ * ‖Complex.exp (Complex.I * (t * y : ℝ)) - 1‖ + ‖y‖ := by
        simp only [norm_mul, norm_inv, Complex.norm_real, Complex.norm_I, one_mul]
      _ ≤ ‖t‖⁻¹ * ‖t * y‖ + ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (norm_nonneg t))) le_rfl
      _ = 2 * ‖y‖ := by rw [norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]; ring

def gaussianRemainder (s t : ℝ) (ψ η : GaussianCarrier) : GaussianCarrier :=
  t⁻¹ • (characterMultiplier (t * s) ψ - ψ) - Complex.I • η

theorem gaussianRemainder_ae (s t : ℝ) (ψ η : GaussianCarrier)
    (hη : η =ᵐ[standardGaussian] fun x => ((s : ℂ) * x) • ψ x) :
    gaussianRemainder s t ψ η =ᵐ[standardGaussian]
      fun x => characterRemainder t (s * x) • ψ x := by
  filter_upwards [hη, characterMultiplier_ae (t * s) ψ,
    Lp.coeFn_sub (characterMultiplier (t * s) ψ) ψ,
    Lp.coeFn_smul (t⁻¹) (characterMultiplier (t * s) ψ - ψ),
    Lp.coeFn_smul Complex.I η,
    Lp.coeFn_sub (t⁻¹ • (characterMultiplier (t * s) ψ - ψ)) (Complex.I • η)]
    with x hη hc hs ht hi hr
  rw [gaussianRemainder, hr, Pi.sub_apply, ht, Pi.smul_apply, hi, Pi.smul_apply,
    hs, Pi.sub_apply, hc, hη]
  simp only [characterRemainder, character, Complex.ofReal_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_sub, smul_smul, ← sub_smul]
  congr 2
  push_cast
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv,
    Complex.ofReal_mul, mul_assoc]
  ring

set_option maxHeartbeats 600000 in
theorem gaussianRemainder_bound (s t : ℝ) (ψ η : GaussianCarrier)
    (hη : η =ᵐ[standardGaussian] fun x => ((s : ℂ) * x) • ψ x) :
    ∀ᵐ x ∂standardGaussian,
      ‖characterRemainder t (s * x) • ψ x‖ ^ 2 ≤ 4 * ‖η x‖ ^ 2 := by
  filter_upwards [hη] with x hx
  have hb := mul_le_mul_of_nonneg_right (characterRemainder_bound t (s * x))
    (norm_nonneg (ψ x))
  have hnorm : ‖characterRemainder t (s * x) • ψ x‖ ≤ 2 * ‖η x‖ := by
    rw [hx, norm_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real]
    simpa [norm_mul, mul_assoc] using hb
  calc
    _ ≤ (2 * ‖η x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 4 * ‖η x‖ ^ 2 := by rw [mul_pow]; norm_num

theorem gaussian_norm_sq (v : GaussianCarrier) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂standardGaussian := by
  have hre := integral_re (L2.integrable_inner (𝕜 := ℂ) v v)
  simp only [RCLike.re_eq_complex_re] at hre
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  simp only [RCLike.re_eq_complex_re]
  rw [← hre]
  exact integral_congr_ae (Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (v x))

theorem gaussianRemainder_tendsto (s : ℝ) (ψ η : GaussianCarrier)
    (hη : η =ᵐ[standardGaussian] fun x => ((s : ℂ) * x) • ψ x) :
    Tendsto (fun t => gaussianRemainder s t ψ η) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun t x => ‖characterRemainder t (s * x) • ψ x‖ ^ 2
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) standardGaussian := by
    have hm : Continuous (fun x : ℝ => characterRemainder t (s * x)) := by
      unfold characterRemainder
      fun_prop
    exact (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψ)).norm.pow 2
  have hint : Integrable (fun x => 4 * ‖η x‖ ^ 2) standardGaussian :=
    ((Lp.memLp η).norm.integrable_sq).const_mul 4
  have hlim : ∀ᵐ x ∂standardGaussian,
      Tendsto (fun t => F t x) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun x => by
      have hx : Tendsto (fun t => characterRemainder t (s * x) • ψ x)
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Carrier)) := by
        simpa only [zero_smul] using (characterRemainder_tendsto (s * x)).smul_const (ψ x)
      simpa only [F, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0)] using hx.norm.pow 2
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := standardGaussian) (bound := fun x => 4 * ‖η x‖ ^ 2)
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun t => (gaussianRemainder_bound s t ψ η hη).mono
      (fun x hx => by
        change ‖‖characterRemainder t (s * x) • ψ x‖ ^ 2‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖characterRemainder t (s * x) • ψ x‖))]
        exact hx))
    hint hlim
  have heq (t : ℝ) : ‖gaussianRemainder s t ψ η‖ ^ 2 = ∫ x, F t x ∂standardGaussian := by
    rw [gaussian_norm_sq]
    apply integral_congr_ae
    filter_upwards [gaussianRemainder_ae s t ψ η hη] with x hx
    change ‖gaussianRemainder s t ψ η x‖ ^ 2 = ‖characterRemainder t (s * x) • ψ x‖ ^ 2
    exact congrArg (fun v : Carrier => ‖v‖ ^ 2) hx
  have hsq : Tendsto (fun t => ‖gaussianRemainder s t ψ η‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by simpa only [heq, integral_zero] using ht
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hn' : Tendsto (fun t => ‖gaussianRemainder s t ψ η‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using hn'

theorem characterMultiplier_hasDerivAt (s : ℝ) (ψ η : GaussianCarrier)
    (hη : η =ᵐ[standardGaussian] fun x => ((s : ℂ) * x) • ψ x) :
    HasDerivAt (fun t : ℝ => characterMultiplier (t * s) ψ) (Complex.I • η) 0 := by
  have hz : characterMultiplier (0 * s) ψ = ψ := by
    apply Lp.ext
    filter_upwards [characterMultiplier_ae (0 * s) ψ] with x hx
    simpa [character] using hx
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht := (gaussianRemainder_tendsto s ψ η hη).add_const (Complex.I • η)
  simpa only [gaussianRemainder, sub_add_cancel, zero_add, hz] using ht

theorem fullWeyl_phase_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE) (k : Sector 1)
    (hf : sqrtOnePhoton hCE k ≠ 0) (ψ : (freeEnergy hCE).domain) :
    HasDerivAt (fun t : ℝ => fullWeyl (direction (sqrtOnePhoton hCE k) t) (ψ : Carrier))
      (Complex.I • fieldOnFree hCE k ψ) 0 := by
  let E := sourceEmbedding (sqrtOnePhoton hCE k) hf
  have hd := characterMultiplier_hasDerivAt ‖sqrtOnePhoton hCE k‖
    (E (ψ : Carrier)) (E (fieldOnFree hCE k ψ))
    (physical_field_coordinate hCE k hf ψ)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  apply E.isometry.tendsto_nhds_iff.mpr
  have hmap (r : ℝ) (v : Carrier) : E (r • v) = r • E v :=
    E.toLinearMap.map_smul_of_tower r v
  have hw (t : ℝ) : E (fullWeyl (direction (sqrtOnePhoton hCE k) t) (ψ : Carrier)) =
      characterMultiplier (t * ‖sqrtOnePhoton hCE k‖) (E (ψ : Carrier)) :=
    sourceEmbedding_weyl _ hf t _
  simpa only [Function.comp_def, hmap, E.map_sub, E.map_smul, hw] using hd

end RecognitionPhysics.Derivation.Foundation.NativePhotonPhaseGenerator
