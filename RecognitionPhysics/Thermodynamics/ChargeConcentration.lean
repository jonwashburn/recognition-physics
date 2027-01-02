import RecognitionPhysics.Thermodynamics.ChargeSpectrum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A law that depends on the observation time

The family itself is independent of the slope a. The limiting rate at
time a(n+1) depends on a even when all characteristic functions are
integrable and converge uniformly, and the sequence satisfies the
first-moment tightness criterion whenever the base law has that moment.
-/

noncomputable section
namespace RecognitionPhysics.Thermodynamics.ChargeConcentration

open Filter MeasureTheory NativeChargeSpectralGoldenRule ChargeSpectrum
open scoped Topology ENNReal

/-- A probability law with weight p on the second component. -/
def blend (μ ν : ProbabilityMeasure ℝ) (p : Set.Icc (0 : ℝ) 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 - p.val) • (μ : Measure ℝ) + ENNReal.ofReal p.val • (ν : Measure ℝ), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.property.2) p.property.1]
    simp⟩

theorem blend_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : ProbabilityMeasure ℝ} (p : Set.Icc (0 : ℝ) 1) {f : ℝ → E}
    (hμ : Integrable f (μ : Measure ℝ)) (hν : Integrable f (ν : Measure ℝ)) :
    (∫ x, f x ∂(blend μ ν p : Measure ℝ)) =
      (1 - p.val) • (∫ x, f x ∂(μ : Measure ℝ)) + p.val • (∫ x, f x ∂(ν : Measure ℝ)) := by
  change (∫ x, f x ∂(ENNReal.ofReal (1 - p.val) • (μ : Measure ℝ) +
    ENNReal.ofReal p.val • (ν : Measure ℝ))) = _
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2), ENNReal.toReal_ofReal p.property.1]

theorem blend_charFun (μ ν : ProbabilityMeasure ℝ) (p : Set.Icc (0 : ℝ) 1) (t : ℝ) :
    charFun (blend μ ν p : Measure ℝ) t =
      ((1 - p.val : ℝ) : ℂ) * charFun (μ : Measure ℝ) t +
        p.val * charFun (ν : Measure ℝ) t := by
  simp only [charFun_eq_integral_innerProbChar]
  rw [blend_integral p ((BoundedContinuousFunction.innerProbChar t).integrable _)
    ((BoundedContinuousFunction.innerProbChar t).integrable _), Complex.real_smul, Complex.real_smul]

/-- A vanishing mixture weight suffices, regardless of the second component. -/
theorem blend_weak (μ : ProbabilityMeasure ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (p : ℕ → Set.Icc (0 : ℝ) 1) (hp : Tendsto (fun n => (p n).val) atTop (𝓝 0)) :
    Tendsto (fun n => blend μ (ν n) (p n)) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have h : Tendsto (fun n => (p n).val • (∫ x, f x ∂(ν n : Measure ℝ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show
      Tendsto (fun n => (p n).val * ‖f‖) atTop (𝓝 0) by simpa using hp.mul_const ‖f‖)
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p n).property.1]
    apply mul_le_mul_of_nonneg_left _ (p n).property.1
    simpa using norm_integral_le_of_norm_le_const
      (ae_of_all (ν n : Measure ℝ) f.norm_coe_le_norm)
  simp only [blend_integral _ (f.integrable _) (f.integrable _)]
  simpa only [sub_zero, one_smul, add_zero] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).smul
      (tendsto_const_nhds (x := ∫ x, f x ∂(μ : Measure ℝ)))).add h

def window (n : ℕ) : ℝ := (n : ℝ) + 1

theorem window_pos (n : ℕ) : 0 < window n := by unfold window; positivity

theorem window_limit : Tendsto window atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

def weight (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(window n)⁻¹, inv_nonneg.mpr (window_pos n).le, inv_le_one_of_one_le₀
    (by unfold window; simp)⟩

theorem weight_limit : Tendsto (fun n => (weight n).val) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp window_limit

def narrow (μ : ProbabilityMeasure ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  μ.map (f := fun x => (window n)⁻¹ ^ 2 * x) (by fun_prop)

/-- At size N = n+1 put a fraction 1/N of the law on the scale 1/N². -/
def concentrated (μ : ProbabilityMeasure ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  blend μ (narrow μ n) (weight n)

theorem concentrated_weak (μ : ProbabilityMeasure ℝ) :
    Tendsto (concentrated μ) atTop (𝓝 μ) :=
  blend_weak μ (narrow μ) weight weight_limit

theorem concentrated_integrable (μ : ProbabilityMeasure ℝ)
    (hμ : Integrable (charFun (μ : Measure ℝ))) (n : ℕ) :
    Integrable (charFun (concentrated μ n : Measure ℝ)) := by
  have hh : Integrable (charFun (narrow μ n : Measure ℝ)) := by
    have hpos := window_pos n
    simp only [narrow, ProbabilityMeasure.toMeasure_map, funext
      (charFun_map_mul (μ := (μ : Measure ℝ)) ((window n)⁻¹ ^ 2))]
    exact (integrable_comp_mul_left_iff _ (by positivity)).mpr hμ
  rw [show charFun (concentrated μ n : Measure ℝ) = _ from
    funext (blend_charFun μ (narrow μ n) (weight n))]
  exact (hμ.const_mul _).add (hh.const_mul _)


theorem response_zero (μ : ProbabilityMeasure ℝ) :
    Tendsto (response (μ : Measure ℝ) 0) (𝓝 0) (𝓝 1) := by
  have h : (∫ _ : ℝ, (1 : ℝ) ∂(μ : Measure ℝ)) = 1 := by simp
  conv_rhs => rw [← h]
  unfold response
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · apply Eventually.of_forall
    intro T
    exact ((Real.continuous_sinc.comp
      (by fun_prop : Continuous (fun x : ℝ => T * (x + 0) / 2))).pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => sinc_bound _
  · exact integrable_const _
  · apply ae_of_all
    intro x
    simpa using ((Real.continuous_sinc.comp (by fun_prop :
      Continuous (fun T : ℝ => T * (x + 0) / 2))).pow 2).tendsto 0

theorem response_blend (μ ν : ProbabilityMeasure ℝ) (p : Set.Icc (0 : ℝ) 1) (T : ℝ) :
    response (blend μ ν p : Measure ℝ) 0 T =
      (1 - p.val) * response (μ : Measure ℝ) 0 T +
        p.val * response (ν : Measure ℝ) 0 T := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.sinc (T * (x + 0) / 2) ^ 2)
    ((Real.continuous_sinc.comp (by fun_prop : Continuous (fun x : ℝ => T * (x + 0) / 2))).pow 2)
    1 (fun _ => sinc_bound _)
  exact blend_integral p (f.integrable _) (f.integrable _)

theorem response_narrow (μ : ProbabilityMeasure ℝ) (n : ℕ) (a : ℝ) :
    response (narrow μ n : Measure ℝ) 0 (a * window n) =
      response (μ : Measure ℝ) 0 (a * (weight n).val) := by
  unfold response narrow
  rw [ProbabilityMeasure.toMeasure_map, integral_map (by fun_prop)]
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    have hn := window_pos n
    simp only [weight, add_zero]
    congr 2
    field_simp
  · exact ((Real.continuous_sinc.comp (by fun_prop :
      Continuous (fun x : ℝ => (a * window n) * (x + 0) / 2))).pow 2).aestronglyMeasurable

theorem concentrated_rate (μ : ProbabilityMeasure ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    finiteTimeCoefficient (charFun (concentrated μ n : Measure ℝ)) 0 (a * window n) /
        (a * window n : ℝ) =
      ((1 - (weight n).val : ℝ) : ℂ) *
        (finiteTimeCoefficient (charFun (μ : Measure ℝ)) 0 (a * window n) / (a * window n : ℝ)) +
      ((a * response (μ : Measure ℝ) 0 (a * (weight n).val) : ℝ) : ℂ) := by
  have hn := window_pos n
  rw [rate_eq _ _ (mul_pos ha hn), rate_eq _ _ (mul_pos ha hn), concentrated,
    response_blend, response_narrow]
  norm_cast
  rw [show (weight n).val = (window n)⁻¹ by rfl]
  field_simp

/-- One weakly convergent sequence. Every individual law and its limit have
    integrable characteristic functions. At every positive slope a the diagonal
    rate exceeds the limit-law rate at frequency zero by exactly a. -/
theorem shifted_limit (μ : ProbabilityMeasure ℝ) (hμ : Integrable (charFun (μ : Measure ℝ)))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => finiteTimeCoefficient (charFun (concentrated μ n : Measure ℝ)) 0
        (a * window n) / (a * window n : ℝ)) atTop
      (𝓝 (spectralTransform (charFun (μ : Measure ℝ)) 0 + a)) := by
  have hb := (finiteTimeCoefficient_rate_limit _ hμ 0).comp (window_limit.const_mul_atTop ha)
  have hz : Tendsto (fun n => a * (weight n).val) atTop (𝓝 0) := by
    simpa using weight_limit.const_mul a
  have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).sub weight_limit)
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((response_zero μ).comp hz).const_mul a)
  simp only [concentrated_rate μ _ ha]
  simpa only [sub_zero, Complex.ofReal_one, one_mul, mul_one, Function.comp_def]
    using (h1.mul hb).add h2

theorem no_common_bound (μ : ProbabilityMeasure ℝ) (hμ : Integrable (charFun (μ : Measure ℝ))) :
    ¬ ∃ g : ℝ → ℝ, Integrable g ∧ ∀ n, ∀ᵐ t, ‖charFun (concentrated μ n : Measure ℝ) t‖ ≤ g t := by
  rintro ⟨g,hg,hb⟩
  have hh := tendsto_nhds_unique
    (joint_rate (concentrated_weak μ) hg hb (window_limit.const_mul_atTop zero_lt_one) 0)
    (shifted_limit μ hμ zero_lt_one)
  simp at hh

/-- Uniform control on the characteristic functions themselves, with no bound
    on the observation time. -/
theorem concentrated_charFun_bound (μ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    ‖charFun (concentrated μ n : Measure ℝ) t - charFun (μ : Measure ℝ) t‖ ≤
       (weight n).val * 2 := by
  rw [concentrated, blend_charFun, show
    ((1 - (weight n).val : ℝ) : ℂ) * charFun (μ : Measure ℝ) t +
    (weight n).val * charFun (narrow μ n : Measure ℝ) t - charFun (μ : Measure ℝ) t =
    (weight n).val * (charFun (narrow μ n : Measure ℝ) t - charFun (μ : Measure ℝ) t)
    by push_cast; ring]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight n).property.1]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add (norm_charFun_le_one _) (norm_charFun_le_one _)).trans (by norm_num)))
      (weight n).property.1

/-- The same sequence satisfies the public tightness criterion whenever
    the original law has a finite absolute first moment. -/
theorem concentrated_tight (μ : ProbabilityMeasure ℝ)
    (hμ : Integrable (fun x => |x|) (μ : Measure ℝ)) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ Set.range (concentrated μ)} := by
  have hnarrow (n : ℕ) : Integrable (fun x => |x|) (narrow μ n : Measure ℝ) := by
    unfold narrow
    rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, abs_mul] using hμ.const_mul |(window n)⁻¹ ^ 2|
  apply NativeChargeWeakConvergence.tight_of_coercive_integral_bound _ (fun x => |x|)
    (∫ x, |x| ∂(μ : Measure ℝ)) (fun _ => le_rfl)
  · intro n
    exact (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hnarrow n).smul_measure ENNReal.ofReal_ne_top)
  · intro n
    rw [concentrated, blend_integral _ hμ (hnarrow n), smul_eq_mul, smul_eq_mul]
    have hl : (∫ x, |x| ∂(narrow μ n : Measure ℝ)) ≤ (∫ x, |x| ∂(μ : Measure ℝ)) := by
      unfold narrow
      rw [ProbabilityMeasure.toMeasure_map, integral_map (by fun_prop) (by fun_prop)]
      simp only [abs_mul, integral_const_mul, abs_of_nonneg (sq_nonneg (window n)⁻¹)]
      exact mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _)
        (pow_le_one₀ (weight n).property.1 (weight n).property.2)
    nlinarith [mul_le_mul_of_nonneg_left hl (weight n).property.1]

end RecognitionPhysics.Thermodynamics.ChargeConcentration
