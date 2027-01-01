import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.HydrogenGapRadial

open MeasureTheory Set Real Filter Topology intervalIntegral

noncomputable section

def nu (r : ℝ) : ℝ := r ^ 2 * exp (-2 * r)

theorem nu_pos {r : ℝ} (hr : 0 < r) : 0 < nu r := by unfold nu; positivity

theorem nu_nonneg (r : ℝ) : 0 ≤ nu r := by unfold nu; positivity

theorem nu_continuous : Continuous nu := by unfold nu; fun_prop

theorem hasDerivAt_nu (r : ℝ) :
    HasDerivAt nu (2 * r * exp (-2 * r) - 2 * r ^ 2 * exp (-2 * r)) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun r : ℝ => exp (-2 * r)) (exp (-2 * r) * (-2)) r := by
    have := ((hasDerivAt_id r).const_mul (-2)).exp
    simpa [mul_comm] using this
  have := h1.mul h2
  convert this using 1
  ring

def tail (r : ℝ) : ℝ := exp (-2 * r) * (r ^ 2 / 2 + r / 2 + 1 / 4)

theorem hasDerivAt_tail (r : ℝ) : HasDerivAt tail (-nu r) r := by
  have h2 : HasDerivAt (fun r : ℝ => exp (-2 * r)) (exp (-2 * r) * (-2)) r := by
    have := ((hasDerivAt_id r).const_mul (-2)).exp
    simpa [mul_comm] using this
  have h3 : HasDerivAt (fun r : ℝ => r ^ 2 / 2 + r / 2 + 1 / 4) (r + 1 / 2) r := by
    have := (((hasDerivAt_pow 2 r).div_const 2).add ((hasDerivAt_id r).div_const 2)).add_const (1 / 4)
    convert this using 1
    simp
  have := h2.mul h3
  unfold tail nu
  convert this using 1
  ring

theorem pow_exp2_tendsto (k : ℕ) : Tendsto (fun r : ℝ => r ^ k * exp (-2 * r)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    positivity
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  have := (((pow_exp2_tendsto 2).div_const 2).add ((pow_exp2_tendsto 1).div_const 2)).add
    ((pow_exp2_tendsto 0).mul_const (1 / 4))
  simp only [zero_div, add_zero, zero_mul] at this
  refine this.congr fun r => ?_
  unfold tail; ring

theorem nu_integrableOn : IntegrableOn nu (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun r => -tail r)
    (fun x _ => (hasDerivAt_tail x).neg.congr_deriv (by ring)) (fun x _ => nu_nonneg x)
    (by simpa using tail_tendsto.neg)

theorem nu_integrableOn_Ioi {a : ℝ} (ha : 0 ≤ a) : IntegrableOn nu (Ioi a) :=
  nu_integrableOn.mono_set (Ioi_subset_Ioi ha)

theorem integral_nu_Ioi {a : ℝ} (ha : 0 ≤ a) : ∫ r in Ioi a, nu r = tail a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun r => -tail r) (f' := nu) (m := 0)
    (fun x _ => (hasDerivAt_tail x).neg.congr_deriv (by ring)) (nu_integrableOn_Ioi ha)
    (by simpa using tail_tendsto.neg)
  linarith

section Primitive

variable (w : ℝ → ℝ)

def Q (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, w s * nu s

def q (r : ℝ) : ℝ := -(Q w r) * exp (2 * r) / r ^ 2

theorem hasDerivAt_Q (hw : Continuous w) (r : ℝ) : HasDerivAt (Q w) (w r * nu r) r :=
  intervalIntegral.integral_hasDerivAt_right ((hw.mul nu_continuous).intervalIntegrable _ _)
    (hw.mul nu_continuous).aestronglyMeasurable.stronglyMeasurableAtFilter (hw.mul nu_continuous).continuousAt

theorem Q_zero : Q w 0 = 0 := by simp [Q]

theorem Q_bound (hw : Continuous w) {B : ℝ} (hB : ∀ r, 0 ≤ r → |w r| ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    |Q w r| ≤ B * r ^ 3 / 3 := by
  unfold Q
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 le_rfl)
  calc |∫ s in (0 : ℝ)..r, w s * nu s| ≤ ∫ s in (0 : ℝ)..r, B * s ^ 2 := by
        apply intervalIntegral.abs_integral_le_integral_abs hr |>.trans
        apply intervalIntegral.integral_mono_on hr
        · exact ((hw.mul nu_continuous).abs).intervalIntegrable _ _
        · exact (by fun_prop : Continuous fun s : ℝ => B * s ^ 2).intervalIntegrable _ _
        · intro s hs
          have hs0 : 0 ≤ s := hs.1
          rw [abs_mul, abs_of_nonneg (nu_nonneg s)]
          unfold nu
          have he : exp (-2 * s) ≤ 1 := by rw [exp_le_one_iff]; linarith
          have hw' := hB s hs0
          calc |w s| * (s ^ 2 * exp (-2 * s)) ≤ B * (s ^ 2 * 1) :=
                mul_le_mul hw' (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) hB0
            _ = B * s ^ 2 := by ring
    _ = B * r ^ 3 / 3 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]; ring

theorem Q_tail (hw : Continuous w) {R : ℝ} (hR : 0 < R) (hconst : ∀ r, R ≤ r → w r = w R)
    (hmean : ∫ r in Ioi 0, w r * nu r = 0) {r : ℝ} (hr : R ≤ r) :
    Q w r = -(w R) * tail r := by
  have hr0 : 0 ≤ r := le_trans hR.le hr
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ Icc (0 : ℝ) R, |w x| ≤ B :=
    (isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn).imp fun B h x hx => by
      simpa [Real.norm_eq_abs] using h x hx
  have hint : IntegrableOn (fun s => w s * nu s) (Ioi 0) := by
    have hbdd : ∀ x ∈ Ioi (0 : ℝ), ‖w x‖ ≤ max B |w R| := by
      intro x hx
      rw [Real.norm_eq_abs]
      by_cases hxR : x ≤ R
      · exact (hB x ⟨le_of_lt hx, hxR⟩).trans (le_max_left _ _)
      · rw [hconst x (le_of_not_ge hxR)]; exact le_max_right _ _
    exact nu_integrableOn.bdd_mul' (c := max B |w R|) hw.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi hbdd)
  have hsplit : ∫ s in Ioi (0 : ℝ), w s * nu s =
      (∫ s in Ioc (0 : ℝ) r, w s * nu s) + ∫ s in Ioi r, w s * nu s := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hr0)),
      Ioc_union_Ioi_eq_Ioi hr0]
  have htail : ∫ s in Ioi r, w s * nu s = w R * tail r := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => by
      rw [hconst s (le_of_lt (lt_of_le_of_lt hr hs))]), MeasureTheory.integral_const_mul,
      integral_nu_Ioi hr0]
  unfold Q
  rw [intervalIntegral.integral_of_le hr0]
  linarith

end Primitive

def D (w : ℝ → ℝ) (r : ℝ) : ℝ := w r + (3 / r - 3 / 2) * q w r

def G (w : ℝ → ℝ) (r : ℝ) : ℝ := Q w r ^ 2 * ((3 / r - 3 / 2) * (exp (2 * r) / r ^ 2))

theorem hasDerivAt_G (w : ℝ → ℝ) (hw : Continuous w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (G w) (w r ^ 2 * nu r - 3 / 4 * q w r ^ 2 * nu r - D w r ^ 2 * nu r) r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hQ := hasDerivAt_Q w hw r
  have hE : HasDerivAt (fun x : ℝ => exp (2 * x)) (exp (2 * r) * 2) r := by
    have := ((hasDerivAt_id r).const_mul 2).exp
    simpa [mul_comm] using this
  have hinv : HasDerivAt (fun x : ℝ => 3 / x - 3 / 2) (-(3 / r ^ 2)) r := by
    have := ((hasDerivAt_inv hr0).const_mul 3).sub_const (3 / 2)
    convert this using 1
    ring
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hfac := hinv.mul (hE.div hsq (pow_ne_zero 2 hr0))
  have hQ2 := hQ.pow 2
  have h := hQ2.mul hfac
  unfold G
  convert h using 1
  have hneg : exp (-2 * r) = (exp (2 * r))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  have hE0 : exp (2 * r) ≠ 0 := (Real.exp_pos _).ne'
  simp only [q, D, nu, hneg, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

section Main

variable {w : ℝ → ℝ} {R : ℝ}

theorem bound_of_const {f : ℝ → ℝ} (hf : Continuous f) (hR : 0 < R) (hc : ∀ r, R < r → f r = f (R + 1)) :
    ∃ B, 0 ≤ B ∧ ∀ r, 0 ≤ r → |f r| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun r hr => ?_⟩
  by_cases hrR : r ≤ R + 1
  · have := hB r ⟨hr, hrR⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · have h1 := hc r (by linarith)
    have := hB (R + 1) ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs] at this
    rw [h1]; exact this.trans (le_max_left _ _)

theorem deriv_eq_zero (hconst : ∀ r, R ≤ r → w r = w R) {r : ℝ} (hr : R < r) : deriv w r = 0 := by
  have hev : w =ᶠ[𝓝 r] fun _ => w R := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using hconst x (le_of_lt hx)
  rw [hev.deriv_eq]; simp

theorem q_tail (hw : Continuous w) (hR : 0 < R) (hconst : ∀ r, R ≤ r → w r = w R)
    (hmean : ∫ r in Ioi 0, w r * nu r = 0) {r : ℝ} (hr : R ≤ r) :
    q w r = w R * ((r ^ 2 / 2 + r / 2 + 1 / 4) / r ^ 2) := by
  have hr0 : r ≠ 0 := (lt_of_lt_of_le hR hr).ne'
  have hneg : exp (-2 * r) = (exp (2 * r))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  have hE0 : exp (2 * r) ≠ 0 := (Real.exp_pos _).ne'
  rw [q, Q_tail w hw hR hconst hmean hr, tail, hneg]
  field_simp

theorem q_bound (hw : Continuous w) (hR : 0 < R) (hconst : ∀ r, R ≤ r → w r = w R)
    (hmean : ∫ r in Ioi 0, w r * nu r = 0) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ r, 0 ≤ r → |w r| ≤ B) :
    ∃ Cq, 0 ≤ Cq ∧ (∀ r, 0 < r → |q w r| ≤ Cq) ∧
      ∀ r, 0 < r → r ≤ max 1 R → |q w r| ≤ B * r * exp (2 * max 1 R) / 3 := by
  set R1 := max 1 R with hR1
  have hnear : ∀ r, 0 < r → r ≤ R1 → |q w r| ≤ B * r * exp (2 * R1) / 3 := by
    intro r hr hrR
    have hQ := Q_bound w hw hB hr.le
    rw [q, abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < r ^ 2),
      div_le_iff₀ (by positivity)]
    have he : exp (2 * r) ≤ exp (2 * R1) := Real.exp_le_exp.mpr (by linarith)
    calc |Q w r| * exp (2 * r) ≤ (B * r ^ 3 / 3) * exp (2 * R1) :=
          mul_le_mul hQ he (Real.exp_pos _).le (by positivity)
      _ = B * r * exp (2 * R1) / 3 * r ^ 2 := by ring
  refine ⟨max (B * R1 * exp (2 * R1) / 3) (|w R| * (5 / 4)), le_max_of_le_right (by positivity), ?_, hnear⟩
  intro r hr
  by_cases hrR : r ≤ R1
  · refine (hnear r hr hrR).trans (le_max_of_le_left ?_)
    have : r ≤ R1 := hrR
    gcongr
  · push_neg at hrR
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hrR.le
    rw [q_tail hw hR hconst hmean (le_trans (le_max_right _ _) hrR.le), abs_mul]
    refine le_max_of_le_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith

theorem D_bound (hw : Continuous w) (hR : 0 < R) (hconst : ∀ r, R ≤ r → w r = w R)
    (hmean : ∫ r in Ioi 0, w r * nu r = 0) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ r, 0 ≤ r → |w r| ≤ B) :
    ∃ CD, ∀ r, 0 < r → |D w r| ≤ CD := by
  obtain ⟨Cq, hCq0, hCq, hnear⟩ := q_bound hw hR hconst hmean hB0 hB
  set R1 := max 1 R
  refine ⟨B + B * exp (2 * R1) + 5 * Cq, fun r hr => ?_⟩
  have hw' := hB r hr.le
  have hq := hCq r hr
  unfold D
  have htri : |w r + (3 / r - 3 / 2) * q w r| ≤ |w r| + |3 / r * q w r| + |3 / 2 * q w r| := by
    have : w r + (3 / r - 3 / 2) * q w r = w r + 3 / r * q w r - 3 / 2 * q w r := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_add_le (w r) (3 / r * q w r)])
  refine htri.trans ?_
  have h3 : |3 / 2 * q w r| ≤ 2 * Cq := by
    rw [abs_mul]; nlinarith [abs_nonneg (q w r)]
  by_cases hrR : r ≤ R1
  · have hn := hnear r hr hrR
    have h2 : |3 / r * q w r| ≤ B * exp (2 * R1) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / r)]
      calc 3 / r * |q w r| ≤ 3 / r * (B * r * exp (2 * R1) / 3) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = B * exp (2 * R1) := by field_simp
    nlinarith [Real.exp_pos (2 * R1)]
  · push_neg at hrR
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hrR.le
    have h2 : |3 / r * q w r| ≤ 3 * Cq := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / r)]
      have : 3 / r ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith [abs_nonneg (q w r)]
    nlinarith [Real.exp_pos (2 * R1), mul_nonneg hB0 (Real.exp_pos (2 * R1)).le]

theorem Q_eq_q (w : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : Q w r = -(q w r * nu r) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hneg : exp (-2 * r) = (exp (2 * r))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  have hE0 : exp (2 * r) ≠ 0 := (Real.exp_pos _).ne'
  unfold q nu
  rw [hneg]
  field_simp

set_option maxHeartbeats 4000000 in

theorem radial_gap (hw1 : ContDiff ℝ 1 w) (hR : 0 < R) (hconst : ∀ r, R ≤ r → w r = w R)
    (hmean : ∫ r in Ioi 0, w r * nu r = 0) :
    3 / 4 * ∫ r in Ioi 0, w r ^ 2 * nu r ≤ ∫ r in Ioi 0, deriv w r ^ 2 * nu r := by
  have hw : Continuous w := hw1.continuous
  have hdw : Continuous (deriv w) := hw1.continuous_deriv le_rfl
  have hderiv : ∀ r, HasDerivAt w (deriv w r) r := fun r =>
    ((hw1.differentiable (by norm_num)) r).hasDerivAt
  obtain ⟨B, hB0, hB⟩ := bound_of_const hw hR
    (fun r hr => by rw [hconst r hr.le, hconst (R + 1) (by linarith)])
  obtain ⟨B', hB'0, hB'⟩ := bound_of_const hdw hR
    (fun r hr => by rw [deriv_eq_zero hconst hr, deriv_eq_zero hconst (by linarith)])
  obtain ⟨Cq, hCq0, hCq, -⟩ := q_bound hw hR hconst hmean hB0 hB
  obtain ⟨CD, hCD⟩ := D_bound hw hR hconst hmean hB0 hB
  have hQc : Continuous (Q w) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_Q w hw r).continuousAt
  have hqm : Measurable (q w) := by
    unfold q
    exact ((hQc.measurable.neg).mul (by fun_prop)).div (by fun_prop)
  have hDm : Measurable (D w) := by
    unfold D
    exact hw.measurable.add ((by fun_prop : Measurable fun r : ℝ => 3 / r - 3 / 2).mul hqm)
  have hI : ∀ g : ℝ → ℝ, Measurable g → ∀ C, (∀ r, 0 < r → |g r| ≤ C) →
      IntegrableOn (fun r => g r * nu r) (Ioi 0) := fun g hg C hC =>
    nu_integrableOn.bdd_mul' (c := C) hg.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
        rw [Real.norm_eq_abs]; exact hC r hr)
  have sq_le : ∀ {x C : ℝ}, |x| ≤ C → |x ^ 2| ≤ C ^ 2 := fun h => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have i_ww := hI (fun r => w r ^ 2) (hw.measurable.pow_const 2) (B ^ 2) (fun r hr => sq_le (hB r hr.le))
  have i_qq := hI (fun r => q w r ^ 2) (hqm.pow_const 2) (Cq ^ 2) (fun r hr => sq_le (hCq r hr))
  have i_DD := hI (fun r => D w r ^ 2) (hDm.pow_const 2) (CD ^ 2) (fun r hr => sq_le (hCD r hr))
  have i_dd := hI (fun r => deriv w r ^ 2) (hdw.measurable.pow_const 2) (B' ^ 2)
    (fun r hr => sq_le (hB' r hr.le))
  have i_dq := hI (fun r => deriv w r * q w r) (hdw.measurable.mul hqm) (B' * Cq)
    (fun r hr => by rw [abs_mul]; exact mul_le_mul (hB' r hr.le) (hCq r hr) (abs_nonneg _) hB'0)
  beta_reduce at i_ww i_qq i_DD i_dd i_dq

  have tend1 : Tendsto (fun r => w r * Q w r) atTop (𝓝 0) := by
    have h := (tail_tendsto.const_mul (-(w R))).const_mul (w R)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    rw [hconst r hr, Q_tail w hw hR hconst hmean hr]
  have int1 : IntegrableOn (fun r => deriv w r * Q w r + w r * (w r * nu r)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (i_dq.neg.add i_ww) (fun r hr => ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, Pi.add_apply]
    rw [Q_eq_q w hr]; ring
  have ftc1 := integral_Ioi_of_hasDerivAt_of_tendsto (hw.mul hQc).continuousWithinAt
    (fun r _ => (hderiv r).mul (hasDerivAt_Q w hw r)) int1 tend1
  rw [Q_zero, mul_zero, sub_zero] at ftc1

  have hG0 : G w 0 = 0 := by simp [G, Q_zero]
  have contG : ContinuousWithinAt (G w) (Ici 0) 0 := by
    rw [ContinuousWithinAt, hG0]
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun r : ℝ => B ^ 2 / 9 * (3 * |r| ^ 3 + 2 * |r| ^ 4) * exp 2)
      (𝓝[Ici 0] 0) (𝓝 0))
    · filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with r hr
      obtain ⟨hr0, hr1⟩ := hr
      have hr0' : (0 : ℝ) ≤ r := hr0
      rw [abs_of_nonneg hr0', Real.norm_eq_abs]
      rcases eq_or_lt_of_le hr0' with h | hpos
      · rw [← h, hG0]; simp
      · have hQ := Q_bound w hw hB hpos.le
        have hr1' : r < 1 := hr1
        have he : exp (2 * r) ≤ exp 2 := Real.exp_le_exp.mpr (by linarith)
        unfold G
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0:ℝ) < r ^ 2),
          abs_pow]
        have h3 : |3 / r - 3 / 2| ≤ 3 / r + 3 / 2 := by
          rw [abs_le]; constructor <;> nlinarith [div_pos (by norm_num : (0:ℝ) < 3) hpos]
        have hQ2 : |Q w r| ^ 2 ≤ (B * r ^ 3 / 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hQ 2
        calc |Q w r| ^ 2 * (|3 / r - 3 / 2| * (exp (2 * r) / r ^ 2))
            ≤ (B * r ^ 3 / 3) ^ 2 * ((3 / r + 3 / 2) * (exp 2 / r ^ 2)) := by
              apply mul_le_mul hQ2 _ (by positivity) (by positivity)
              exact mul_le_mul h3 (div_le_div_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
          _ = B ^ 2 / 9 * (3 * r ^ 3 + 3 / 2 * r ^ 4) * exp 2 := by field_simp; ring
          _ ≤ B ^ 2 / 9 * (3 * r ^ 3 + 2 * r ^ 4) * exp 2 := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith [pow_nonneg hr0' 4]
    · have hc : Continuous fun r : ℝ => B ^ 2 / 9 * (3 * |r| ^ 3 + 2 * |r| ^ 4) * exp 2 := by fun_prop
      have := hc.tendsto 0
      simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have tendG : Tendsto (G w) atTop (𝓝 0) := by
    set K := w R ^ 2 * (25 / 16) * (9 / 2) with hK
    refine squeeze_zero_norm' ?_ (((pow_exp2_tendsto 2).const_mul K).trans (by simp))
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    have hrR : R ≤ r := le_trans (le_max_left _ _) hr
    have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
    have hr0 : 0 < r := by linarith
    set p := r ^ 2 / 2 + r / 2 + 1 / 4 with hpdef
    have hQ2 : Q w r ^ 2 * exp (2 * r) = w R ^ 2 * p ^ 2 * exp (-2 * r) := by
      rw [Q_tail w hw hR hconst hmean hrR, tail]
      have e : exp (-2 * r) ^ 2 * exp (2 * r) = exp (-2 * r) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
      calc (-(w R) * (exp (-2 * r) * p)) ^ 2 * exp (2 * r)
          = w R ^ 2 * p ^ 2 * (exp (-2 * r) ^ 2 * exp (2 * r)) := by ring
        _ = w R ^ 2 * p ^ 2 * exp (-2 * r) := by rw [e]
    have hGr : G w r = (Q w r ^ 2 * exp (2 * r)) * ((3 / r - 3 / 2) / r ^ 2) := by
      unfold G; ring
    have hp : p ≤ 5 / 4 * r ^ 2 := by rw [hpdef]; nlinarith
    have hp0 : 0 ≤ p := by rw [hpdef]; positivity
    have h3 : |3 / r - 3 / 2| ≤ 9 / 2 := by
      have : 3 / r ≤ 3 := by rw [div_le_iff₀ hr0]; linarith
      rw [abs_le]; constructor <;> nlinarith [div_pos (by norm_num : (0:ℝ) < 3) hr0]
    have hp2 : p ^ 2 ≤ 25 / 16 * r ^ 4 := by nlinarith [pow_le_pow_left₀ hp0 hp 2]
    rw [hGr, hQ2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ w R ^ 2 * p ^ 2 * exp (-2 * r)),
      abs_div, abs_of_pos (by positivity : (0:ℝ) < r ^ 2)]
    calc w R ^ 2 * p ^ 2 * exp (-2 * r) * (|3 / r - 3 / 2| / r ^ 2)
        ≤ w R ^ 2 * (25 / 16 * r ^ 4) * exp (-2 * r) * ((9 / 2) / r ^ 2) := by
          gcongr
      _ = K * (r ^ 2 * exp (-2 * r)) := by rw [hK]; field_simp
  have intG : IntegrableOn (fun r => w r ^ 2 * nu r - 3 / 4 * q w r ^ 2 * nu r - D w r ^ 2 * nu r)
      (Ioi 0) := by
    refine IntegrableOn.congr_fun ((i_ww.sub (i_qq.const_mul (3 / 4))).sub i_DD) (fun r _ => ?_)
      measurableSet_Ioi
    simp only [Pi.sub_apply]; ring
  have ftc2 := integral_Ioi_of_hasDerivAt_of_tendsto contG (fun r hr => hasDerivAt_G w hw hr) intG tendG
  rw [hG0, sub_zero] at ftc2

  set I := ∫ r in Ioi 0, w r ^ 2 * nu r with hIdef
  set J := ∫ r in Ioi 0, q w r ^ 2 * nu r with hJdef
  set A := ∫ r in Ioi 0, deriv w r ^ 2 * nu r with hAdef
  set C := ∫ r in Ioi 0, deriv w r * q w r * nu r with hCdef
  have e1 : I = C := by
    have hsplit : ∫ r in Ioi 0, (deriv w r * Q w r + w r * (w r * nu r)) = -C + I := by
      calc ∫ r in Ioi 0, (deriv w r * Q w r + w r * (w r * nu r))
          = ∫ r in Ioi 0, (-(deriv w r * q w r * nu r) + w r ^ 2 * nu r) :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
              show deriv w r * Q w r + w r * (w r * nu r) = -(deriv w r * q w r * nu r) + w r ^ 2 * nu r
              rw [Q_eq_q w hr]; ring)
        _ = (∫ r in Ioi 0, -(deriv w r * q w r * nu r)) + ∫ r in Ioi 0, w r ^ 2 * nu r :=
            MeasureTheory.integral_add i_dq.neg i_ww
        _ = -C + I := by rw [MeasureTheory.integral_neg]
    rw [hsplit] at ftc1
    linarith
  have e2 : I - 3 / 4 * J - ∫ r in Ioi 0, D w r ^ 2 * nu r = 0 := by
    have hlin : ∫ r in Ioi 0, (w r ^ 2 * nu r - 3 / 4 * q w r ^ 2 * nu r - D w r ^ 2 * nu r) =
        I - 3 / 4 * J - ∫ r in Ioi 0, D w r ^ 2 * nu r := by
      calc ∫ r in Ioi 0, (w r ^ 2 * nu r - 3 / 4 * q w r ^ 2 * nu r - D w r ^ 2 * nu r)
          = ∫ r in Ioi 0, ((w r ^ 2 * nu r - 3 / 4 * (q w r ^ 2 * nu r)) - D w r ^ 2 * nu r) := by
            congr 1; funext r; ring
        _ = (∫ r in Ioi 0, (w r ^ 2 * nu r - 3 / 4 * (q w r ^ 2 * nu r))) -
              ∫ r in Ioi 0, D w r ^ 2 * nu r :=
            MeasureTheory.integral_sub (i_ww.sub (i_qq.const_mul (3 / 4))) i_DD
        _ = ((∫ r in Ioi 0, w r ^ 2 * nu r) - ∫ r in Ioi 0, 3 / 4 * (q w r ^ 2 * nu r)) -
              ∫ r in Ioi 0, D w r ^ 2 * nu r := by
            rw [MeasureTheory.integral_sub i_ww (i_qq.const_mul (3 / 4))]
        _ = I - 3 / 4 * J - ∫ r in Ioi 0, D w r ^ 2 * nu r := by
            rw [MeasureTheory.integral_const_mul]
    rw [← hlin]; exact ftc2
  have hDnn : 0 ≤ ∫ r in Ioi 0, D w r ^ 2 * nu r :=
    setIntegral_nonneg measurableSet_Ioi fun r hr => mul_nonneg (sq_nonneg _) (nu_nonneg r)
  have hJ : 3 / 4 * J ≤ I := by linarith

  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + 2 * C * t + J := by
    intro t
    have hint : IntegrableOn (fun r => (t * deriv w r + q w r) ^ 2 * nu r) (Ioi 0) := by
      refine IntegrableOn.congr_fun (((i_dd.const_mul (t * t)).add (i_dq.const_mul (2 * t))).add i_qq)
        (fun r _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply]; ring
    have h0 : 0 ≤ ∫ r in Ioi 0, (t * deriv w r + q w r) ^ 2 * nu r :=
      setIntegral_nonneg measurableSet_Ioi fun r _ => mul_nonneg (sq_nonneg _) (nu_nonneg r)
    have hexp : ∫ r in Ioi 0, (t * deriv w r + q w r) ^ 2 * nu r =
        A * (t * t) + 2 * C * t + J := by
      calc ∫ r in Ioi 0, (t * deriv w r + q w r) ^ 2 * nu r
          = ∫ r in Ioi 0, ((t * t) * (deriv w r ^ 2 * nu r) + (2 * t) * (deriv w r * q w r * nu r) +
              q w r ^ 2 * nu r) := by
            congr 1; funext r; ring
        _ = (∫ r in Ioi 0, ((t * t) * (deriv w r ^ 2 * nu r) + (2 * t) * (deriv w r * q w r * nu r))) +
              ∫ r in Ioi 0, q w r ^ 2 * nu r :=
            MeasureTheory.integral_add ((i_dd.const_mul _).add (i_dq.const_mul _)) i_qq
        _ = ((∫ r in Ioi 0, (t * t) * (deriv w r ^ 2 * nu r)) +
              ∫ r in Ioi 0, (2 * t) * (deriv w r * q w r * nu r)) + ∫ r in Ioi 0, q w r ^ 2 * nu r := by
            rw [MeasureTheory.integral_add (i_dd.const_mul _) (i_dq.const_mul _)]
        _ = A * (t * t) + 2 * C * t + J := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun r _ => mul_nonneg (sq_nonneg _) (nu_nonneg r)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r _ => mul_nonneg (sq_nonneg _) (nu_nonneg r)
  have hCS : C ^ 2 ≤ A * J := by nlinarith
  rw [← e1] at hCS
  nlinarith [mul_nonneg hA hI0]

end Main

end

end RecognitionPhysics.Derivation.Foundation.HydrogenGapRadial
