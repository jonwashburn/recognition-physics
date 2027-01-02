import RecognitionPhysics.Thermodynamics.ChargeConcentration
import RecognitionPhysics.Thermodynamics.NativeChargeLogMomentLimit
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A common weak and spectral limit leaves log-moment growth free

A mathematical family of real probability laws separates the three limits.
The Gaussian components below are examples, with no physical fit assumed.
-/

noncomputable section
namespace RecognitionPhysics.Thermodynamics.ChargeMomentSeparation

open Filter MeasureTheory ProbabilityTheory NativeChargeSpectralGoldenRule
  NativeChargeLogMomentLimit ChargeSpectrum ChargeConcentration
open scoped Topology

/-- Mean m and variance two, so the correlation envelope is exp(-t²). -/
def normal (m : ℝ) : ProbabilityMeasure ℝ := ⟨gaussianReal m 2, inferInstance⟩

theorem normal_norm (m t : ℝ) :
    ‖charFun (normal m : Measure ℝ) t‖ = Real.exp (-(1 : ℝ) * t^2) := by
  change ‖charFun (gaussianReal m 2) t‖ = _
  rw [charFun_gaussianReal, Complex.norm_exp]
  congr 1
  norm_num [pow_two, Complex.mul_re, Complex.mul_im]

theorem normal_integrable (m : ℝ) : Integrable (charFun (normal m : Measure ℝ)) := by
  rw [← integrable_norm_iff stronglyMeasurable_charFun.aestronglyMeasurable]
  simp only [normal_norm]
  exact integrable_exp_neg_mul_sq zero_lt_one

theorem normal_first_moment (m : ℝ) :
    Integrable (fun x => |x|) (normal m : Measure ℝ) := by
  have h : Integrable id (gaussianReal m 2) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  exact h.abs

theorem normal_exp_integrable (m : ℝ) : Integrable Real.exp (normal m : Measure ℝ) := by
  simpa using (integrable_exp_mul_gaussianReal (μ := m) (v := 2) 1)

theorem normal_moment (m : ℝ) :
    (∫ x, Real.exp x ∂(normal m : Measure ℝ)) = Real.exp (m + 1) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := 2)) 1
  norm_num [mgf] at h
  exact h

/-- A concrete instance of the changing-time failure. The public tightness
    premise and integrability of every correlation all hold. -/
theorem normal_counterexample :
    let μ := normal 0
    let ν := concentrated μ
    IsTightMeasureSet {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ Set.range ν} ∧
    Tendsto ν atTop (𝓝 μ) ∧ Integrable (charFun (μ : Measure ℝ)) ∧
    (∀ n, Integrable (charFun (ν n : Measure ℝ))) ∧
    ∀ a : ℝ, 0 < a →
      Tendsto (fun n => finiteTimeCoefficient (charFun (ν n : Measure ℝ)) 0
        (a * window n) / (a * window n : ℝ)) atTop
        (𝓝 (spectralTransform (charFun (μ : Measure ℝ)) 0 + a)) := by
  exact ⟨concentrated_tight _ (normal_first_moment 0), concentrated_weak _,
    normal_integrable 0, concentrated_integrable _ (normal_integrable 0),
    fun _ ha => shifted_limit _ (normal_integrable 0) ha⟩

def rareWeight (s : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max s 0), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (le_max_right _ _))⟩

def rare (r s : ℝ) : ProbabilityMeasure ℝ :=
  blend (normal 0) (normal ((1 + r) * s)) (rareWeight s)

theorem rare_weak (r : ℝ) :
    Tendsto (fun n : ℕ => rare r n) atTop (𝓝 (normal 0)) := by
  apply blend_weak (normal 0) (fun n : ℕ => normal ((1 + r) * n))
    (fun n : ℕ => rareWeight n)
  simpa [rareWeight, Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem rare_bound (r s t : ℝ) :
    ‖charFun (rare r s : Measure ℝ) t‖ ≤ Real.exp (-(1 : ℝ) * t^2) := by
  rw [rare, blend_charFun]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (rareWeight s).property.1,
    abs_of_nonneg (sub_nonneg.mpr (rareWeight s).property.2), normal_norm, normal_norm]
  exact le_of_eq (by ring)

theorem rare_joint_rate (r : ℝ) {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) (ω : ℝ) :
    Tendsto (fun n : ℕ => finiteTimeCoefficient (charFun (rare r n : Measure ℝ)) ω (S n) / S n)
      atTop (𝓝 (spectralTransform (charFun (normal 0 : Measure ℝ)) ω)) :=
  joint_rate (rare_weak r) (integrable_exp_neg_mul_sq zero_lt_one)
    (fun n => ae_of_all _ (rare_bound r n)) hS ω

theorem rare_exp_integrable (r s : ℝ) :
    Integrable Real.exp (rare r s : Measure ℝ) :=
  ((normal_exp_integrable 0).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((normal_exp_integrable ((1 + r) * s)).smul_measure ENNReal.ofReal_ne_top)

/-- Use the exponential moment at argument one of the very same time-indexed law. -/
def moment (r s : ℝ) : ℝ := ∫ x, Real.exp x ∂(rare r s : Measure ℝ)

theorem rare_moment (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    moment r s = Real.exp 1 * (1 - Real.exp (-s) + Real.exp (r * s)) := by
  rw [moment, rare, blend_integral _ (normal_exp_integrable 0)
    (normal_exp_integrable _), normal_moment, normal_moment, smul_eq_mul, smul_eq_mul]
  simp only [rareWeight, max_eq_left hs, zero_add]
  rw [← Real.exp_add, show -s + ((1 + r) * s + 1) = 1 + r * s by ring,
    Real.exp_add]
  ring

theorem rare_growth {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun s : ℝ => Real.log (moment r s) / s) atTop (𝓝 r) := by
  apply log_growth_of_exponential_bounds _ r (Real.exp 1) (2 * Real.exp 1)
    (Real.exp_pos _) (by positivity)
  intro s hs
  rw [rare_moment r hs]
  have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hu := Real.one_le_exp_iff.mpr (mul_nonneg hr hs)
  constructor
  · nlinarith [mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (Real.exp_pos 1).le
      (show 0 ≤ Real.exp (r * s) - 1 + Real.exp (-s) by linarith [Real.exp_pos (-s)])]

/-- Weak convergence alone bounds the exponential moment away from zero
    eventually, provided it exists. A finite limiting log rate cannot be negative. -/
theorem weak_growth_nonneg {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto μ atTop (𝓝 ν))
    (hi : ∀ n, Integrable Real.exp (μ n : Measure ℝ)) {r : ℝ}
    (hr : Tendsto (fun n => Real.log (∫ x, Real.exp x ∂(μ n : Measure ℝ)) / n)
      atTop (𝓝 r)) : 0 ≤ r := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.exp (min x 0)) (by fun_prop) 1 (by
      intro x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (min_le_right _ _))
  let b := ∫ x, f x ∂(ν : Measure ℝ)
  have hb : 0 < b := by
    apply (integral_pos_iff_support_of_nonneg
      (fun x => (Real.exp_pos (min x 0)).le) (f.integrable (ν : Measure ℝ))).mpr
    have hs : Function.support (fun x : ℝ => Real.exp (min x 0)) = Set.univ :=
      Set.eq_univ_of_forall (fun x => ne_of_gt (Real.exp_pos (min x 0)))
    rw [hs, measure_univ]
    norm_num
  have hwf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f)
  have hl : Tendsto (fun n : ℕ => Real.log (b / 2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hwf.eventually_const_lt (show b / 2 < b by linarith)] with n hn
  have hm : (∫ x, f x ∂(μ n : Measure ℝ)) ≤ ∫ x, Real.exp x ∂(μ n : Measure ℝ) :=
    integral_mono (f.integrable _) (hi n) (fun x => Real.exp_le_exp.mpr (min_le_left x 0))
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (hn.le.trans hm))
    (Nat.cast_nonneg n)

/-- Exact range with a fixed Gaussian weak limit, one fixed correlation
    envelope, and the same limiting rate at every frequency along every
    growing observation time. The time argument of each law is sampled at
    integers for the weak and spectral limits and is real for log growth. -/
theorem attainable_growth_iff (r : ℝ) :
    (∃ μ : ℝ → ProbabilityMeasure ℝ,
      Tendsto (fun n : ℕ => μ n) atTop (𝓝 (normal 0)) ∧
      (∀ s, Integrable Real.exp (μ s : Measure ℝ)) ∧
      (∀ s t, ‖charFun (μ s : Measure ℝ) t‖ ≤ Real.exp (-(1 : ℝ) * t^2)) ∧
      (∀ S : ℕ → ℝ, Tendsto S atTop atTop → ∀ ω : ℝ,
        Tendsto (fun n : ℕ => finiteTimeCoefficient (charFun (μ n : Measure ℝ)) ω (S n) / S n)
          atTop (𝓝 (spectralTransform (charFun (normal 0 : Measure ℝ)) ω))) ∧
      Tendsto (fun s : ℝ => Real.log (∫ x, Real.exp x ∂(μ s : Measure ℝ)) / s)
        atTop (𝓝 r)) ↔ 0 ≤ r := by
  constructor
  · rintro ⟨μ, hw, hi, _, _, hr⟩
    exact weak_growth_nonneg hw (fun n => hi n) (hr.comp tendsto_natCast_atTop_atTop)
  · intro hr
    exact ⟨rare r, rare_weak r, rare_exp_integrable r, rare_bound r,
      fun _ hS => rare_joint_rate r hS, rare_growth hr⟩

end RecognitionPhysics.Thermodynamics.ChargeMomentSeparation
