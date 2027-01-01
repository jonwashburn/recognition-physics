import RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumExpectation
import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianMoments

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumNormTail

open MeasureTheory ProbabilityTheory
open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonGaussianEmbedding NativePhotonGaussianMoments
open NativePhotonRawOnFree NativePhotonRawVacuumExpectation
open NativePhotonWeightedInsertion NativePhotonWeightedFieldHamiltonian
open NativeRawContactMultiplier
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ GaussianCarrier := inferInstance

theorem gaussian_third_moment (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) ^ 3 * Complex.exp (z * x) ∂standardGaussian) =
      (3 * z + z ^ 3) * Complex.exp (z ^ 2 / 2) := by
  have hm := hasDerivAt_integral_pow_mul_exp (gaussian_exp_interior z) 2
  have hf : (fun w : ℂ => ∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (w * x)
      ∂standardGaussian) = fun w : ℂ => (1 + w ^ 2) * Complex.exp (w ^ 2 / 2) :=
    funext gaussian_second_moment
  rw [hf] at hm
  have hd : HasDerivAt (fun w : ℂ => (1 + w ^ 2) * Complex.exp (w ^ 2 / 2))
      ((3 * z + z ^ 3) * Complex.exp (z ^ 2 / 2)) z := by
    convert ((hasDerivAt_const z 1).add ((hasDerivAt_id z).pow 2)).mul
      (((hasDerivAt_id z).pow 2).div_const 2).cexp using 1 <;>
      simp only [Pi.add_apply, Pi.pow_apply, id_eq] <;> ring
  exact hm.unique hd

theorem gaussian_fourth_moment (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) ^ 4 * Complex.exp (z * x) ∂standardGaussian) =
      (3 + 6 * z ^ 2 + z ^ 4) * Complex.exp (z ^ 2 / 2) := by
  have hm := hasDerivAt_integral_pow_mul_exp (gaussian_exp_interior z) 3
  have hf : (fun w : ℂ => ∫ x : ℝ, (x : ℂ) ^ 3 * Complex.exp (w * x)
      ∂standardGaussian) = fun w : ℂ => (3 * w + w ^ 3) * Complex.exp (w ^ 2 / 2) :=
    funext gaussian_third_moment
  rw [hf] at hm
  have hd : HasDerivAt (fun w : ℂ => (3 * w + w ^ 3) * Complex.exp (w ^ 2 / 2))
      ((3 + 6 * z ^ 2 + z ^ 4) * Complex.exp (z ^ 2 / 2)) z := by
    convert (((hasDerivAt_id z).const_mul 3).add ((hasDerivAt_id z).pow 3)).mul
      (((hasDerivAt_id z).pow 2).div_const 2).cexp using 1 <;>
      simp only [Pi.add_apply, Pi.pow_apply, id_eq] <;> ring
  exact hm.unique hd

theorem gaussian_power_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) standardGaussian := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (X := fun x : ℝ => x) (μ := standardGaussian) (v := 0) (by simp [standardGaussian]) n)

theorem gaussian_second_integral : (∫ x : ℝ, x ^ 2 ∂standardGaussian) = 1 := by
  have h := gaussian_second_moment 0
  norm_num at h
  have hc : (∫ x : ℝ, (x : ℂ) ^ 2 ∂standardGaussian) =
      Complex.ofReal (∫ x : ℝ, x ^ 2 ∂standardGaussian) := by
    simp only [← Complex.ofReal_pow]
    exact integral_ofReal (𝕜 := ℂ)
  rw [hc] at h
  exact_mod_cast h

theorem gaussian_fourth_integral : (∫ x : ℝ, x ^ 4 ∂standardGaussian) = 3 := by
  have h := gaussian_fourth_moment 0
  norm_num at h
  have hc : (∫ x : ℝ, (x : ℂ) ^ 4 ∂standardGaussian) =
      Complex.ofReal (∫ x : ℝ, x ^ 4 ∂standardGaussian) := by
    simp only [← Complex.ofReal_pow]
    exact integral_ofReal (𝕜 := ℂ)
  rw [hc] at h
  exact_mod_cast h

def rawDensity (ell sigma x : ℝ) : ℝ := rawF (ell + sigma * x) ^ 2

def centeredDensity (ell sigma x : ℝ) : ℝ :=
  (rawF (ell + sigma * x) - rawF ell) ^ 2

theorem rawDensity_le (ell sigma x : ℝ) :
    rawDensity ell sigma x ≤ 2 * (rawF ell) ^ 2 + 2 * sigma ^ 2 * x ^ 2 := by
  have h := rawF_shift_bound ell (sigma * x)
  have hs : (rawF (ell + sigma * x)) ^ 2 ≤ (|sigma * x| + rawF ell) ^ 2 :=
    pow_le_pow_left₀ (rawF_nonneg _) h 2
  have ha : |sigma * x| ^ 2 = sigma ^ 2 * x ^ 2 := by rw [sq_abs, mul_pow]
  unfold rawDensity
  nlinarith [sq_nonneg (|sigma * x| - rawF ell)]

theorem centeredDensity_le (ell sigma x : ℝ) :
    centeredDensity ell sigma x ≤ sigma ^ 2 * x ^ 2 := by
  have h := rawF_lipschitz.dist_le_mul (ell + sigma * x) ell
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [centeredDensity, sq_abs, mul_pow] using hs

theorem rawDensity_integrable (ell sigma : ℝ) :
    Integrable (rawDensity ell sigma) standardGaussian := by
  have hm := (integrable_const (2 * rawF ell ^ 2)).add
    ((gaussian_power_integrable 2).const_mul (2 * sigma ^ 2))
  apply hm.mono' ((rawF_lipschitz.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))).pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact rawDensity_le ell sigma x

theorem centeredDensity_integrable (ell sigma : ℝ) :
    Integrable (centeredDensity ell sigma) standardGaussian := by
  apply ((gaussian_power_integrable 2).const_mul (sigma ^ 2)).mono'
    (((rawF_lipschitz.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact centeredDensity_le ell sigma x

theorem rawOnFree_vacuum_norm_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) :
    ‖rawOnFree hCE h hg ell (domainVacuum hCE)‖ ^ 2 =
      ∫ x : ℝ, rawDensity ell ‖sqrtOnePhoton hCE h‖ x ∂standardGaussian := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  let r := rawOnFree hCE h hg ell (domainVacuum hCE)
  have hi : inner ℂ r r =
      Complex.ofReal (∫ x : ℝ, rawDensity ell ‖sqrtOnePhoton hCE h‖ x ∂standardGaussian) := by
    rw [← E.inner_map_map r r, L2.inner_def]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := standardGaussian)
      (f := rawDensity ell ‖sqrtOnePhoton hCE h‖))
    apply integral_congr_ae
    filter_upwards [sourceEmbedding_vacuum_ae (sqrtOnePhoton hCE h) hg,
      rawOnFree_coordinate hCE h hg ell (domainVacuum hCE)] with x hv hr
    change E vacuum x = vacuum at hv
    change E r x = (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) • E vacuum x at hr
    rw [hr, hv, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      vacuum_norm, Complex.conj_ofReal]
    simp [rawDensity, pow_two]
  rw [inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow] using hi

theorem rawOnFree_vacuum_centered_norm_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ) :
    ‖rawOnFree hCE h hg ell (domainVacuum hCE) - (rawF ell : ℂ) • vacuum‖ ^ 2 =
      ∫ x : ℝ, centeredDensity ell ‖sqrtOnePhoton hCE h‖ x ∂standardGaussian := by
  let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
  let r := rawOnFree hCE h hg ell (domainVacuum hCE) - (rawF ell : ℂ) • vacuum
  have hrmap : E r = E (rawOnFree hCE h hg ell (domainVacuum hCE)) -
      (rawF ell : ℂ) • E vacuum := by
    change E (rawOnFree hCE h hg ell (domainVacuum hCE) -
      (rawF ell : ℂ) • vacuum) = _
    rw [map_sub, map_smul]
  have hi : inner ℂ r r =
      Complex.ofReal (∫ x : ℝ, centeredDensity ell ‖sqrtOnePhoton hCE h‖ x ∂standardGaussian) := by
    rw [← E.inner_map_map r r, L2.inner_def]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := standardGaussian)
      (f := centeredDensity ell ‖sqrtOnePhoton hCE h‖))
    apply integral_congr_ae
    filter_upwards [sourceEmbedding_vacuum_ae (sqrtOnePhoton hCE h) hg,
      rawOnFree_coordinate hCE h hg ell (domainVacuum hCE),
      Lp.coeFn_sub (E (rawOnFree hCE h hg ell (domainVacuum hCE)))
        ((rawF ell : ℂ) • E vacuum), Lp.coeFn_smul (rawF ell : ℂ) (E vacuum)]
      with x hv hr hsub hsmul
    have hx : E r x =
        ((rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) - rawF ell : ℝ) : ℂ) • vacuum := by
      change E vacuum x = vacuum at hv
      change E (rawOnFree hCE h hg ell (domainVacuum hCE)) x =
        (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ) • E vacuum x at hr
      simp only [hrmap, hsub, Pi.sub_apply, hsmul, Pi.smul_apply,
        hr, hv, ← sub_smul, ← Complex.ofReal_sub]
    rw [hx, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      vacuum_norm, Complex.conj_ofReal]
    simp [centeredDensity, pow_two]
  rw [inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow] using hi

def compactIntegral (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ x in Set.Icc (-R) R, f x ∂standardGaussian

def tailIntegral (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ x in (Set.Icc (-R) R)ᶜ, f x ∂standardGaussian

theorem compact_add_tail {f : ℝ → ℝ} (hf : Integrable f standardGaussian) (R : ℝ) :
    compactIntegral f R + tailIntegral f R = ∫ x, f x ∂standardGaussian :=
  integral_add_compl measurableSet_Icc hf

theorem raw_tail_bound (ell sigma : ℝ) {R : ℝ} (hR : 0 < R) :
    tailIntegral (rawDensity ell sigma) R ≤
      2 * ((rawF ell) ^ 2 + 3 * sigma ^ 2) / R ^ 2 := by
  let p := fun x : ℝ => (2 * rawF ell ^ 2 * x ^ 2 + 2 * sigma ^ 2 * x ^ 4) / R ^ 2
  have hp : Integrable p standardGaussian :=
    (((gaussian_power_integrable 2).const_mul (2 * rawF ell ^ 2)).add
      ((gaussian_power_integrable 4).const_mul (2 * sigma ^ 2))).div_const _
  have hb : ∀ x, (Set.Icc (-R) R)ᶜ.indicator (rawDensity ell sigma) x ≤ p x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      dsimp [p]
      positivity
    · have hrabs : R ≤ |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans (le_of_lt hx) (le_abs_self x)
      have hsq : R ^ 2 ≤ x ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hR.le hrabs 2
      rw [Set.indicator_of_mem hx]
      have hmajor := rawDensity_le ell sigma x
      have hpoly := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ 2 * rawF ell ^ 2 + 2 * sigma ^ 2 * x ^ 2 by positivity)
      dsimp [p]
      apply (le_div_iff₀ (pow_pos hR 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hmajor (sq_nonneg R)]
  rw [tailIntegral, ← integral_indicator measurableSet_Icc.compl]
  have hi := integral_mono
    ((rawDensity_integrable ell sigma).indicator measurableSet_Icc.compl) hp hb
  have he : (∫ x : ℝ, p x ∂standardGaussian) =
      2 * ((rawF ell) ^ 2 + 3 * sigma ^ 2) / R ^ 2 := by
    rw [integral_div, integral_add
      ((gaussian_power_integrable 2).const_mul (2 * rawF ell ^ 2))
      ((gaussian_power_integrable 4).const_mul (2 * sigma ^ 2)),
      integral_const_mul, integral_const_mul, gaussian_second_integral, gaussian_fourth_integral]
    ring
  exact hi.trans_eq he

theorem centered_tail_bound (ell sigma : ℝ) {R : ℝ} (hR : 0 < R) :
    tailIntegral (centeredDensity ell sigma) R ≤ 3 * sigma ^ 2 / R ^ 2 := by
  let p := fun x : ℝ => sigma ^ 2 * x ^ 4 / R ^ 2
  have hp : Integrable p standardGaussian :=
    ((gaussian_power_integrable 4).const_mul (sigma ^ 2)).div_const _
  have hb : ∀ x, (Set.Icc (-R) R)ᶜ.indicator (centeredDensity ell sigma) x ≤ p x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      dsimp [p]
      positivity
    · have hrabs : R ≤ |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans (le_of_lt hx) (le_abs_self x)
      have hsq : R ^ 2 ≤ x ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hR.le hrabs 2
      rw [Set.indicator_of_mem hx]
      have hm := centeredDensity_le ell sigma x
      have hpoly := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ sigma ^ 2 * x ^ 2 by positivity)
      dsimp [p]
      apply (le_div_iff₀ (pow_pos hR 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg R)]
  rw [tailIntegral, ← integral_indicator measurableSet_Icc.compl]
  have hi := integral_mono
    ((centeredDensity_integrable ell sigma).indicator measurableSet_Icc.compl) hp hb
  have he : (∫ x : ℝ, p x ∂standardGaussian) = 3 * sigma ^ 2 / R ^ 2 := by
    rw [integral_div, integral_const_mul, gaussian_fourth_integral]
    ring
  exact hi.trans_eq he

theorem raw_vacuum_norm_sq_enclosure {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ)
    {R : ℝ} (hR : 0 < R) :
    compactIntegral (rawDensity ell ‖sqrtOnePhoton hCE h‖) R ≤
        ‖rawOnFree hCE h hg ell (domainVacuum hCE)‖ ^ 2 ∧
      ‖rawOnFree hCE h hg ell (domainVacuum hCE)‖ ^ 2 ≤
        compactIntegral (rawDensity ell ‖sqrtOnePhoton hCE h‖) R +
          2 * ((rawF ell) ^ 2 + 3 * ‖sqrtOnePhoton hCE h‖ ^ 2) / R ^ 2 := by
  rw [rawOnFree_vacuum_norm_sq, ← compact_add_tail (rawDensity_integrable _ _) R]
  have hn : 0 ≤ tailIntegral (rawDensity ell ‖sqrtOnePhoton hCE h‖) R :=
    integral_nonneg fun x => sq_nonneg _
  exact ⟨by linarith, add_le_add (le_refl _) (raw_tail_bound ell _ hR)⟩

theorem centered_vacuum_norm_sq_enclosure {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ)
    {R : ℝ} (hR : 0 < R) :
    compactIntegral (centeredDensity ell ‖sqrtOnePhoton hCE h‖) R ≤
        ‖rawOnFree hCE h hg ell (domainVacuum hCE) - (rawF ell : ℂ) • vacuum‖ ^ 2 ∧
      ‖rawOnFree hCE h hg ell (domainVacuum hCE) - (rawF ell : ℂ) • vacuum‖ ^ 2 ≤
        compactIntegral (centeredDensity ell ‖sqrtOnePhoton hCE h‖) R +
          3 * ‖sqrtOnePhoton hCE h‖ ^ 2 / R ^ 2 := by
  rw [rawOnFree_vacuum_centered_norm_sq,
    ← compact_add_tail (centeredDensity_integrable _ _) R]
  have hn : 0 ≤ tailIntegral (centeredDensity ell ‖sqrtOnePhoton hCE h‖) R :=
    integral_nonneg fun x => sq_nonneg _
  exact ⟨by linarith, add_le_add (le_refl _) (centered_tail_bound ell _ hR)⟩

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumNormTail
