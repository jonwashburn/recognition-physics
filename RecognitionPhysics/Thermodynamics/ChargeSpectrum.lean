import RecognitionPhysics.Thermodynamics.NativeChargeSpectralGoldenRule
import RecognitionPhysics.Thermodynamics.NativeChargeWeakConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite observation of a characteristic function

The link to a probability law is the explicit substitution `C = charFun μ`.
A triangular time window gives a squared sinc kernel, including at resonance.
This separates the atom, fixed-time and absolutely integrable limits.
-/

noncomputable section
namespace RecognitionPhysics.Thermodynamics.ChargeSpectrum

open Filter MeasureTheory NativeChargeSpectralGoldenRule
open scoped Topology

/-- Integrate the affine weight on one half of the time window. -/
theorem ramp_integral (T s a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (∫ t in a..b, ((T : ℂ) + s * t) * Complex.exp (t * z)) =
      Complex.exp (b * z) * (((T : ℂ) + s * b) / z - s / z^2) -
      Complex.exp (a * z) * (((T : ℂ) + s * a) / z - s / z^2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Complex.exp (t * z) * (((T : ℂ) + s * t) / z - s / z^2))
  · intro x _
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    convert ((hd.mul_const z).cexp.mul
      ((((hd.const_mul (s : ℂ)).const_add (T : ℂ)).div_const z).sub_const ((s : ℂ)/z^2))) using 1
    field_simp
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The triangular lag integral includes the value at zero frequency. -/
theorem triangle_integral {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (∫ t in -T..T, ((T - |t| : ℝ) : ℂ) * Complex.exp (t * ((u : ℂ) * Complex.I))) =
      ((T ^ 2 * Real.sinc (T * u / 2) ^ 2 : ℝ) : ℂ) := by
  let z : ℂ := u * Complex.I
  have split : (∫ t in -T..T, ((T - |t| : ℝ) : ℂ) * Complex.exp (t * z)) =
      (∫ t in -T..0, ((T : ℂ) + (1 : ℝ) * t) * Complex.exp (t * z)) +
      (∫ t in 0..T, ((T : ℂ) + (-1 : ℝ) * t) * Complex.exp (t * z)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := (0 : ℝ)) (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at ht
      simp [abs_of_nonpos ht.2, sub_eq_add_neg]
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      simp [abs_of_nonneg ht.1, sub_eq_add_neg]
  rw [split]
  by_cases hu : u = 0
  · simp only [z, hu, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, zero_div, Real.sinc_zero, one_pow]
    rw [intervalIntegral.integral_add (by exact continuous_const.intervalIntegrable _ _)
      (Complex.continuous_ofReal.intervalIntegrable _ _),
      intervalIntegral.integral_add (by exact continuous_const.intervalIntegrable _ _)
        (Complex.continuous_ofReal.neg.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral.integral_neg, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_id, integral_id]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  rw [ramp_integral T 1 (-T) 0 hz, ramp_integral T (-1) 0 T hz,
      Real.sinc_of_ne_zero (by positivity : T * u / 2 ≠ 0), div_pow,
      Real.sin_sq_eq_half_sub, show 2 * (T * u / 2) = T * u by ring]
  push_cast
  simp only [zero_mul, Complex.exp_zero, one_mul]
  rw [Complex.cos]
  have hz2 : z^2 = -(u : ℂ)^2 := by
    rw [show z = (u : ℂ) * Complex.I by rfl, mul_pow, Complex.I_sq, mul_neg_one]
  rw [show (T : ℂ) * z = T * (u : ℂ) * Complex.I by unfold z; ring,
    show -(T : ℂ) * z = -(T * (u : ℂ)) * Complex.I by unfold z; ring, hz2]
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
  field_simp
  ring

/-- At positive observation time the coefficient is an average of nonnegative
    squared sinc kernels. The plus sign in the phase centers it at minus omega. -/
theorem coefficient_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ)
    {T : ℝ} (hT : 0 < T) :
    finiteTimeCoefficient (charFun μ) ω T =
      ((T ^ 2 * ∫ x, Real.sinc (T * (x + ω) / 2) ^ 2 ∂μ : ℝ) : ℂ) := by
  let K := fun (t x : ℝ) => (T : ℂ) * observationWindow T t *
    Complex.exp (t * (((x + ω : ℝ) : ℂ) * Complex.I))
  have hint : Integrable (Function.uncurry K)
      ((volume.restrict (Set.uIoc (-T) T)).prod μ) := by
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
    have hw := observationWindow_continuous T
    refine (integrable_const T).mono ?_ (ae_of_all _ ?_)
    · exact (show Continuous (Function.uncurry K) by
        simp only [K]
        fun_prop).aestronglyMeasurable
    · rintro ⟨t,x⟩
      simp only [Function.uncurry, K, norm_mul, Complex.norm_exp,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT.le,
        abs_of_nonneg (observationWindow_nonneg T t)]
      exact mul_le_of_le_one_right hT.le (observationWindow_le_one hT t)
  calc
    _ = ∫ t in -T..T, ∫ x, K t x ∂μ := by
      unfold finiteTimeCoefficient windowedCorrelation
      rw [← integral_const_mul, intervalIntegral.integral_of_le (by linarith : -T ≤ T),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-T) T)]
      · apply integral_congr_ae
        apply ae_of_all
        intro t
        dsimp only
        rw [frequencyCorrelation, charFun_apply_real, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul]
        apply integral_congr_ae
        apply ae_of_all
        intro x
        simp only [K, mul_assoc, ← Complex.exp_add,
          Complex.ofReal_add]
        ring_nf
      · intro t ht
        have h : T ≤ |t| := by
          by_contra! hh
          exact ht ⟨(abs_lt.mp hh).1, (abs_lt.mp hh).2.le⟩
        have hw : observationWindow T t = 0 :=
          max_eq_right (sub_nonpos.mpr ((one_le_div hT).mpr h))
        simp [hw]
    _ = ∫ x, ∫ t in -T..T, K t x ∂volume ∂μ := intervalIntegral_integral_swap hint
    _ = _ := by
      rw [← integral_const_mul, ← integral_complex_ofReal]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      dsimp only
      rw [← triangle_integral hT (x + ω)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      have hw : T * observationWindow T t = T - |t| := by
        have h : |t| ≤ T := abs_le.mpr ht
        rw [observationWindow, max_eq_left (sub_nonneg.mpr ((div_le_one hT).mpr h))]
        field_simp
      simp only [K, ← Complex.ofReal_mul, hw]

/-- An average in [0,1]. Its dependence on a law is through a single
    bounded continuous test at each finite pair of arguments. -/
def response (μ : Measure ℝ) (ω T : ℝ) : ℝ :=
  ∫ x, Real.sinc (T * (x + ω) / 2) ^ 2 ∂μ

theorem rate_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    finiteTimeCoefficient (charFun μ) ω T / T = ((T * response μ ω T : ℝ) : ℂ) := by
  rw [coefficient_eq μ ω hT]
  unfold response
  have hn := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
  push_cast
  field_simp

theorem response_nonneg (μ : Measure ℝ) (ω T : ℝ) :
    0 ≤ response μ ω T := integral_nonneg fun _ => sq_nonneg _

theorem sinc_bound (z : ℝ) : ‖Real.sinc z ^ 2‖ ≤ 1 := by
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)


/-- Weak convergence passes through the coefficient for every fixed positive time. -/
theorem fixed_time {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 ν)) (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => finiteTimeCoefficient (charFun (μ n : Measure ℝ)) ω T)
      atTop (𝓝 (finiteTimeCoefficient (charFun (ν : Measure ℝ)) ω T)) := by
  simp only [coefficient_eq _ _ hT]
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.sinc (T * (x + ω) / 2) ^ 2)
    ((Real.continuous_sinc.comp (by fun_prop : Continuous (fun x : ℝ => T * (x + ω) / 2))).pow 2)
    1 (fun _ => sinc_bound _)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f).const_mul (T^2))

theorem sinc_decay {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun T : ℝ => Real.sinc (T * u / 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun T : ℝ => 2 / |u| / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le (norm_nonneg _), ?_⟩
  intro b hb
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hb)] with T hT h
  apply lt_of_le_of_lt _ h
  rw [Real.norm_eq_abs, Real.sinc_of_ne_zero (by positivity), abs_div, abs_div,
    abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 1 / (T * |u| / 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = _ := by ring

/-- The quadratic part of the coefficient counts only mass at the resonant point. -/
theorem atom_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ) :
    Tendsto (response μ ω) atTop (𝓝 (μ.real {-ω})) := by
  unfold response
  rw [← integral_indicator_one (μ := μ) (measurableSet_singleton (-ω))]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · apply Eventually.of_forall
    intro T
    exact ((Real.continuous_sinc.comp
      (by fun_prop : Continuous (fun x : ℝ => T * (x + ω) / 2))).pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => sinc_bound _
  · exact integrable_const _
  · apply ae_of_all
    intro x
    by_cases hx : x = -ω
    · subst x
      simp
    · rw [Set.indicator_of_notMem (show x ∉ ({-ω} : Set ℝ) from hx)]
      simpa using (sinc_decay (show x + ω ≠ 0 by exact mt eq_neg_of_add_eq_zero_left hx)).pow 2

/-- The public complex-valued limit lies on the nonnegative real ray under
    the characteristic-function identification and absolute integrability. -/
theorem spectral_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Integrable (charFun μ))
    (ω : ℝ) :
    (spectralTransform (charFun μ) ω).im = 0 ∧ 0 ≤ (spectralTransform (charFun μ) ω).re := by
  have h := finiteTimeCoefficient_rate_limit _ hμ ω
  have hclosed : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  apply hclosed.mem_of_tendsto h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [rate_eq μ ω hT, Complex.ofReal_im, Complex.ofReal_re,
    true_and]
  exact mul_nonneg hT.le (response_nonneg μ _ _)

/-- In particular, the integrability premise excludes every spectral atom. -/
theorem no_atom (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Integrable (charFun μ)) (ω : ℝ) :
    μ.real {-ω} = 0 := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (finiteTimeCoefficient_rate_limit _ hμ ω)
  apply tendsto_nhds_unique (atom_limit μ ω)
  apply (h.div_atTop tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, rate_eq μ ω hT, Complex.ofReal_re, id_eq]
  field_simp

/-- A common integrable bound on the correlations permits observation time and
    the law to vary together. The limit uses the same law as the weak limit. -/
theorem joint_rate {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 ν))
    {g : ℝ → ℝ} (hg : Integrable g)
    (hbound : ∀ n, ∀ᵐ t, ‖charFun (μ n : Measure ℝ) t‖ ≤ g t)
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) (ω : ℝ) :
    Tendsto (fun n => finiteTimeCoefficient (charFun (μ n : Measure ℝ)) ω (S n) / S n)
      atTop (𝓝 (spectralTransform (charFun (ν : Measure ℝ)) ω)) := by
  have hchar (t : ℝ) : Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t)) := by
    simpa only [charFun_eq_integral_innerProbChar] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
        (BoundedContinuousFunction.innerProbChar t)
  suffices Tendsto (fun n =>
      windowedCorrelation (frequencyCorrelation (charFun (μ n : Measure ℝ)) ω) (S n))
      atTop (𝓝 (spectralTransform (charFun (ν : Measure ℝ)) ω)) by
    apply this.congr'
    filter_upwards [hS.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact (finiteTimeCoefficient_per_time _ _ (ne_of_gt hn)).symm
  unfold windowedCorrelation spectralTransform
  apply tendsto_integral_filter_of_dominated_convergence g _ _ hg
  · apply ae_of_all
    intro t
    simpa only [Complex.ofReal_one, one_mul, frequencyCorrelation] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((observationWindow_tendsto t).comp hS)).mul
          ((hchar t).const_mul (Complex.exp (Complex.I * ω * t)))
  · apply Eventually.of_forall
    intro n
    exact (Complex.continuous_ofReal.comp (observationWindow_continuous (S n))).aestronglyMeasurable.mul
      ((show Continuous (fun t : ℝ => Complex.exp (Complex.I * ω * t)) by
        fun_prop).aestronglyMeasurable.mul stronglyMeasurable_charFun.aestronglyMeasurable)
  · filter_upwards [hS.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    filter_upwards [hbound n] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (observationWindow_nonneg _ _),
      frequencyCorrelation_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (observationWindow_le_one hn t)).trans ht

end RecognitionPhysics.Thermodynamics.ChargeSpectrum
