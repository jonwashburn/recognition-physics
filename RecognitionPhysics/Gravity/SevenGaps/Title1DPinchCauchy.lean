import Mathlib

namespace RecognitionPhysics
namespace Gravity
namespace SevenGaps
namespace Title1DPinchCauchy

open Complex MeasureTheory intervalIntegral Set Filter Topology
open scoped Real

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem sub_slit {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  simpa using hz

theorem sub_ne {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 :=
  slitPlane_ne_zero (sub_slit hz x)

theorem hasDerivAt_log_sub {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) - z)) ((x : ℂ) - z)⁻¹ x := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) - z) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).sub_const z
  simpa [one_div] using h1.clog_real (sub_slit hz x)

theorem continuous_inv_sub {z : ℂ} (hz : z.im ≠ 0) : Continuous fun x : ℝ => ((x : ℂ) - z)⁻¹ :=
  (continuous_ofReal.sub continuous_const).inv₀ fun x => sub_ne hz x

theorem integral_inv_sub {z : ℂ} (hz : z.im ≠ 0) (a b : ℝ) :
    ∫ x in a..b, ((x : ℂ) - z)⁻¹ = Complex.log ((b : ℂ) - z) - Complex.log ((a : ℂ) - z) :=
  integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_log_sub hz x)
    ((continuous_inv_sub hz).intervalIntegrable a b)

theorem abs_arg_sub_le {z : ℂ} (hz : z.im ≠ 0) (x y : ℝ) :
    |arg ((x : ℂ) - z) - arg ((y : ℂ) - z)| ≤ π := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hx : 0 ≤ ((x : ℂ) - z).im := by simp; linarith
    have hy : 0 ≤ ((y : ℂ) - z).im := by simp; linarith
    have h1 := arg_nonneg_iff.2 hx
    have h2 := arg_nonneg_iff.2 hy
    have h3 := arg_le_pi ((x : ℂ) - z)
    have h4 := arg_le_pi ((y : ℂ) - z)
    rw [abs_le]; constructor <;> linarith
  · have hx : ((x : ℂ) - z).im < 0 := by simp; linarith
    have hy : ((y : ℂ) - z).im < 0 := by simp; linarith
    have h1 := (arg_neg_iff.2 hx).le
    have h2 := (arg_neg_iff.2 hy).le
    have h3 := neg_pi_lt_arg ((x : ℂ) - z)
    have h4 := neg_pi_lt_arg ((y : ℂ) - z)
    rw [abs_le]; constructor <;> linarith

theorem norm_log_sub_log_le {z : ℂ} (hz : z.im ≠ 0) (x y : ℝ) :
    ‖Complex.log ((x : ℂ) - z) - Complex.log ((y : ℂ) - z)‖ ≤
      |Real.log ‖(x : ℂ) - z‖ - Real.log ‖(y : ℂ) - z‖| + π := by
  have e : Complex.log ((x : ℂ) - z) - Complex.log ((y : ℂ) - z) =
      ((Real.log ‖(x : ℂ) - z‖ - Real.log ‖(y : ℂ) - z‖ : ℝ) : ℂ) +
        ((arg ((x : ℂ) - z) - arg ((y : ℂ) - z) : ℝ) : ℂ) * I := by
    simp only [Complex.log]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith [abs_arg_sub_le hz x y]

theorem norm_sub_sq (x : ℝ) (z : ℂ) : ‖(x : ℂ) - z‖ ^ 2 = (x - z.re) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
  ring

theorem abs_le_norm_sub (x : ℝ) (z : ℂ) : |x - z.re| ≤ ‖(x : ℂ) - z‖ := by
  have h := norm_sub_sq x z
  have h0 : 0 ≤ ‖(x : ℂ) - z‖ := norm_nonneg _
  nlinarith [sq_abs (x - z.re), sq_nonneg z.im, abs_nonneg (x - z.re)]

theorem abs_im_le_norm_sub (x : ℝ) (z : ℂ) : |z.im| ≤ ‖(x : ℂ) - z‖ := by
  have h := norm_sub_sq x z
  have h0 : 0 ≤ ‖(x : ℂ) - z‖ := norm_nonneg _
  nlinarith [sq_abs z.im, sq_nonneg (x - z.re), abs_nonneg z.im]

theorem majorant_le {B₀ B₁ a s d : ℝ} (hB₀ : 0 < B₀) (hB₁ : 0 < B₁) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (h2 : a ≤ 2 * B₀) (hl : a ≤ B₁ * s) (hd : s ≤ d) (hd0 : 0 < d) :
    a / d ≤ 4 * B₀ * B₁ / (B₁ * s + 2 * B₀) := by
  have hden : 0 < B₁ * s + 2 * B₀ := by positivity
  rcases eq_or_lt_of_le hs with h0 | hpos
  · subst h0
    have : a = 0 := le_antisymm (by simpa using hl) ha
    rw [this, zero_div]
    positivity
  · rw [div_le_div_iff₀ hd0 hden]
    have h1 : a * (B₁ * s + 2 * B₀) ≤ 4 * B₀ * B₁ * s := by nlinarith
    have h3 : 4 * B₀ * B₁ * s ≤ 4 * B₀ * B₁ * d := by
      have : 0 ≤ 4 * B₀ * B₁ := by positivity
      nlinarith
    linarith

theorem hasDerivAt_logmaj {B₀ B₁ x₀ : ℝ} (hB₀ : 0 < B₀) (hB₁ : 0 < B₁) (x : ℝ) (hx : x₀ ≤ x) :
    HasDerivAt (fun x => 4 * B₀ * Real.log (B₁ * (x - x₀) + 2 * B₀))
      (4 * B₀ * B₁ / (B₁ * (x - x₀) + 2 * B₀)) x := by
  have hp : 0 < B₁ * (x - x₀) + 2 * B₀ := by nlinarith
  have h := ((((hasDerivAt_id x).sub_const x₀).const_mul B₁).add_const (2 * B₀)).log hp.ne'
  convert h.const_mul (4 * B₀) using 1
  simp
  ring

theorem hasDerivAt_logmaj' {B₀ B₁ x₀ : ℝ} (hB₀ : 0 < B₀) (hB₁ : 0 < B₁) (x : ℝ) (hx : x ≤ x₀) :
    HasDerivAt (fun x => -(4 * B₀ * Real.log (B₁ * (x₀ - x) + 2 * B₀)))
      (4 * B₀ * B₁ / (B₁ * (x₀ - x) + 2 * B₀)) x := by
  have hp : 0 < B₁ * (x₀ - x) + 2 * B₀ := by nlinarith
  have h := ((((hasDerivAt_id x).const_sub x₀).const_mul B₁).add_const (2 * B₀)).log hp.ne'
  convert (h.const_mul (4 * B₀)).neg using 1
  simp
  ring

theorem integral_majorant_le {B₀ B₁ R x₀ : ℝ} (hB₀ : 0 < B₀) (hB₁ : 0 < B₁) (hR : 0 < R)
    (hx₀ : |x₀| ≤ 2 * R) :
    ∫ x in (-(2 * R))..(2 * R), 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) ≤
      8 * B₀ * Real.log (1 + 2 * R * B₁ / B₀) := by
  have hx₀' := abs_le.1 hx₀
  have hcont : Continuous fun x => 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) := by
    refine continuous_const.div (by fun_prop) fun x => ?_
    have := abs_nonneg (x - x₀); positivity
  have hsplit := integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) (-(2 * R)) x₀)
    (hcont.intervalIntegrable (μ := volume) x₀ (2 * R))
  rw [← hsplit]
  have hL : ∫ x in (-(2 * R))..x₀, 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) =
      4 * B₀ * Real.log (B₁ * (x₀ + 2 * R) + 2 * B₀) - 4 * B₀ * Real.log (2 * B₀) := by
    have e : ∫ x in (-(2 * R))..x₀, 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) =
        ∫ x in (-(2 * R))..x₀, 4 * B₀ * B₁ / (B₁ * (x₀ - x) + 2 * B₀) := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      rw [abs_of_nonpos (by linarith [hx.2])]
      ring_nf
    rw [e, integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_logmaj' hB₀ hB₁ x ?_)]
    · simp only [sub_self, mul_zero, zero_add]
      ring_nf
    · refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      refine ContinuousAt.continuousWithinAt ?_
      have : 0 < B₁ * (x₀ - x) + 2 * B₀ := by nlinarith [hx.2]
      exact continuousAt_const.div (by fun_prop) this.ne'
    · rw [uIcc_of_le (by linarith)] at hx
      exact hx.2
  have hR' : ∫ x in x₀..(2 * R), 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) =
      4 * B₀ * Real.log (B₁ * (2 * R - x₀) + 2 * B₀) - 4 * B₀ * Real.log (2 * B₀) := by
    have e : ∫ x in x₀..(2 * R), 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) =
        ∫ x in x₀..(2 * R), 4 * B₀ * B₁ / (B₁ * (x - x₀) + 2 * B₀) := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [e, integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_logmaj hB₀ hB₁ x ?_)]
    · simp only [sub_self, mul_zero, zero_add]
    · refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      refine ContinuousAt.continuousWithinAt ?_
      have : 0 < B₁ * (x - x₀) + 2 * B₀ := by nlinarith [hx.1]
      exact continuousAt_const.div (by fun_prop) this.ne'
    · rw [uIcc_of_le (by linarith)] at hx
      exact hx.1
  rw [hL, hR']
  have h2B : 0 < 2 * B₀ := by positivity
  have hmono : ∀ y, 0 ≤ y → y ≤ 4 * R →
      4 * B₀ * Real.log (B₁ * y + 2 * B₀) - 4 * B₀ * Real.log (2 * B₀) ≤
        4 * B₀ * Real.log (1 + 2 * R * B₁ / B₀) := by
    intro y hy0 hy
    rw [← mul_sub, ← Real.log_div (by positivity) h2B.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    rw [div_le_iff₀ h2B]
    have : B₁ * y ≤ B₁ * (4 * R) := mul_le_mul_of_nonneg_left hy hB₁.le
    have e : (1 + 2 * R * B₁ / B₀) * (2 * B₀) = 2 * B₀ + 4 * R * B₁ := by
      field_simp
      ring
    rw [e]
    linarith
  have h1 := hmono (x₀ + 2 * R) (by linarith) (by linarith)
  have h2 := hmono (2 * R - x₀) (by linarith) (by linarith)
  linarith

theorem log_ratio_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ^ 2 ≤ 9 * b ^ 2)
    (h2 : b ^ 2 ≤ 9 * a ^ 2) : |Real.log a - Real.log b| ≤ Real.log 3 := by
  have h1' : a ≤ 3 * b := by nlinarith
  have h2' : b ≤ 3 * a := by nlinarith
  have l1 : Real.log a ≤ Real.log 3 + Real.log b := by
    rw [← Real.log_mul (by norm_num) hb.ne']
    exact Real.log_le_log ha h1'
  have l2 : Real.log b ≤ Real.log 3 + Real.log a := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log hb h2'
  rw [abs_le]; constructor <;> linarith

theorem norm_cauchy_le {ψ ψ' : ℝ → ℂ} {B₀ B₁ R : ℝ} (hR : 0 < R) (hB₀ : 0 < B₀) (hB₁ : 0 < B₁)
    (hd : ∀ x, HasDerivAt ψ (ψ' x) x) (h0 : ∀ x, ‖ψ x‖ ≤ B₀) (h1 : ∀ x, ‖ψ' x‖ ≤ B₁)
    (hs : ∀ x, R ≤ |x| → ψ x = 0) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ x in (-(2 * R))..(2 * R), ψ x / ((x : ℂ) - z)‖ ≤
      B₀ * (4 + π + Real.log 3 + 8 * Real.log (1 + 2 * R * B₁ / B₀)) := by
  set x₀ := z.re
  have hlip : ∀ x y, ‖ψ x - ψ y‖ ≤ B₁ * |x - y| := by
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := ψ) (s := univ) (C := B₁)
      (fun x _ => (hd x).differentiableAt) (fun x _ => by rw [(hd x).deriv]; exact h1 x)
      convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using h
  have hcψ : Continuous ψ := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogM : 0 ≤ Real.log (1 + 2 * R * B₁ / B₀) := Real.log_nonneg (by
    have : 0 ≤ 2 * R * B₁ / B₀ := by positivity
    linarith)
  have hR2 : -(2 * R) ≤ 2 * R := by linarith

  have hmaj : ∀ x, ‖(ψ x - ψ x₀) / ((x : ℂ) - z)‖ ≤ 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) := by
    intro x
    have hd0 : 0 < ‖(x : ℂ) - z‖ := norm_pos_iff.2 (sub_ne hz x)
    rw [norm_div]
    refine majorant_le hB₀ hB₁ (norm_nonneg _) (abs_nonneg _) ?_ (hlip x x₀) (abs_le_norm_sub x z) hd0
    calc ‖ψ x - ψ x₀‖ ≤ ‖ψ x‖ + ‖ψ x₀‖ := norm_sub_le _ _
      _ ≤ 2 * B₀ := by linarith [h0 x, h0 x₀]
  have hint_sub : IntervalIntegrable (fun x : ℝ => (ψ x - ψ x₀) / ((x : ℂ) - z)) volume
      (-(2 * R)) (2 * R) :=
    ((hcψ.sub continuous_const).div (continuous_ofReal.sub continuous_const)
      fun x => sub_ne hz x).intervalIntegrable _ _
  have hmajc : Continuous fun x => 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) := by
    refine continuous_const.div (by fun_prop) fun x => ?_
    have := abs_nonneg (x - x₀); positivity
  have hsub_le : |x₀| ≤ 2 * R → ‖∫ x in (-(2 * R))..(2 * R), (ψ x - ψ x₀) / ((x : ℂ) - z)‖ ≤
      8 * B₀ * Real.log (1 + 2 * R * B₁ / B₀) := by
    intro hx₀
    refine (norm_integral_le_of_norm_le hR2 (Eventually.of_forall fun x _ => hmaj x)
      (hmajc.intervalIntegrable _ _)).trans ?_
    exact integral_majorant_le hB₀ hB₁ hR hx₀
  rcases le_or_gt |x₀| (2 * R) with hx₀ | hx₀
  · rcases le_or_gt |x₀| R with hx₁ | hx₁
    ·
      have hsplit : ∫ x in (-(2 * R))..(2 * R), ψ x / ((x : ℂ) - z) =
          (∫ x in (-(2 * R))..(2 * R), (ψ x - ψ x₀) / ((x : ℂ) - z)) +
            ψ x₀ * ∫ x in (-(2 * R))..(2 * R), ((x : ℂ) - z)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_sub
          ((continuous_const.mul (continuous_inv_sub hz)).intervalIntegrable _ _)]
        refine integral_congr fun x _ => ?_
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hsplit, integral_inv_sub hz]
      refine (norm_add_le _ _).trans ?_
      have hA := hsub_le hx₀
      have hB : ‖ψ x₀ * (Complex.log (((2 * R : ℝ) : ℂ) - z) - Complex.log (((-(2 * R) : ℝ) : ℂ) - z))‖ ≤
          B₀ * (π + Real.log 3) := by
        rw [norm_mul]
        refine mul_le_mul (h0 x₀) ?_ (norm_nonneg _) hB₀.le
        refine (norm_log_sub_log_le hz _ _).trans ?_
        have hr := abs_le.1 hx₁
        have ea := norm_sub_sq (2 * R) z
        have eb := norm_sub_sq (-(2 * R)) z
        have pa : 0 < ‖((2 * R : ℝ) : ℂ) - z‖ := norm_pos_iff.2 (sub_ne hz _)
        have pb : 0 < ‖((-(2 * R) : ℝ) : ℂ) - z‖ := norm_pos_iff.2 (sub_ne hz _)
        have q1 : (2 * R - x₀) ^ 2 ≤ 9 * (-(2 * R) - x₀) ^ 2 := by nlinarith
        have q2 : (-(2 * R) - x₀) ^ 2 ≤ 9 * (2 * R - x₀) ^ 2 := by nlinarith
        have hy := sq_nonneg z.im
        have := log_ratio_le pa pb (by nlinarith) (by nlinarith)
        linarith
      calc _ ≤ 8 * B₀ * Real.log (1 + 2 * R * B₁ / B₀) + B₀ * (π + Real.log 3) := add_le_add hA hB
        _ ≤ _ := by nlinarith [hB₀.le]
    ·
      have hψ0 : ψ x₀ = 0 := hs x₀ hx₁.le
      have e : ∫ x in (-(2 * R))..(2 * R), ψ x / ((x : ℂ) - z) =
          ∫ x in (-(2 * R))..(2 * R), (ψ x - ψ x₀) / ((x : ℂ) - z) := by
        refine integral_congr fun x _ => ?_
        simp [hψ0]
      rw [e]
      refine (hsub_le hx₀).trans ?_
      nlinarith [Real.pi_pos]
  ·
    have hbound : ∀ x ∈ Set.uIoc (-(2 * R)) (2 * R), ‖ψ x / ((x : ℂ) - z)‖ ≤ B₀ / R := by
      intro x hx
      rw [uIoc_of_le hR2] at hx
      by_cases hxR : R ≤ |x|
      · rw [hs x hxR, zero_div, norm_zero]; positivity
      · push_neg at hxR
        rw [norm_div]
        have hfar : R ≤ ‖(x : ℂ) - z‖ := by
          refine le_trans ?_ (abs_le_norm_sub x z)
          have := abs_sub_abs_le_abs_sub x₀ x
          rw [abs_sub_comm] at this
          linarith
        exact div_le_div₀ hB₀.le (h0 x) hR hfar
    have := norm_integral_le_of_norm_le_const hbound
    rw [show |2 * R - -(2 * R)| = 4 * R by rw [abs_of_nonneg (by linarith)]; ring] at this
    refine this.trans ?_
    rw [show B₀ / R * (4 * R) = 4 * B₀ by field_simp]
    nlinarith [Real.pi_pos]

def zs (z₁ z₂ : ℂ) (s : ℝ) : ℂ := z₂ + (s : ℂ) * (z₁ - z₂)

theorem zs_im (z₁ z₂ : ℂ) (s : ℝ) : (zs z₁ z₂ s).im = (1 - s) * z₂.im + s * z₁.im := by
  simp [zs]
  ring

theorem zs_im_neg {z₁ z₂ : ℂ} (h₁ : z₁.im < 0) (h₂ : z₂.im < 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (zs z₁ z₂ s).im < 0 := by
  rw [zs_im]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_right z₁.im z₂.im) (sub_nonneg.2 hs.2),
    mul_le_mul_of_nonneg_left (le_max_left z₁.im z₂.im) hs.1, max_lt h₁ h₂]

theorem sub_zs_ne {z₁ z₂ : ℂ} (h₁ : z₁.im < 0) (h₂ : z₂.im < 0) (x : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (x : ℂ) - zs z₁ z₂ s ≠ 0 :=
  sub_ne (zs_im_neg h₁ h₂ hs).ne x

theorem inv_mul_eq_integral {z₁ z₂ : ℂ} (h₁ : z₁.im < 0) (h₂ : z₂.im < 0) (x : ℝ) :
    (((x : ℂ) - z₁) * ((x : ℂ) - z₂))⁻¹ = ∫ s in (0 : ℝ)..1, (((x : ℂ) - zs z₁ z₂ s) ^ 2)⁻¹ := by
  have hw : ∀ s ∈ uIcc (0 : ℝ) 1, (x : ℂ) - zs z₁ z₂ s ≠ 0 := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact sub_zs_ne h₁ h₂ x hs
  by_cases he : z₁ = z₂
  · subst he
    have hc : ∀ s, zs z₁ z₁ s = z₁ := fun s => by simp [zs]
    simp only [hc, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [sq]
  · have hne : z₁ - z₂ ≠ 0 := sub_ne_zero.2 he
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => ((x : ℂ) - zs z₁ z₂ s)⁻¹ / (z₁ - z₂))
        ((((x : ℂ) - zs z₁ z₂ s) ^ 2)⁻¹) s := by
      intro s hs
      have hl : HasDerivAt (fun s : ℝ => (x : ℂ) - zs z₁ z₂ s) (-(z₁ - z₂)) s := by
        have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
          simpa using (hasDerivAt_id s).ofReal_comp
        have := ((h0.mul_const (z₁ - z₂)).const_add z₂).const_sub (x : ℂ)
        simpa [zs] using this
      have hinv := (hasDerivAt_inv (hw s hs)).comp s hl
      have := hinv.div_const (z₁ - z₂)
      convert this using 1
      field_simp
    have hcont : ContinuousOn (fun s : ℝ => (((x : ℂ) - zs z₁ z₂ s) ^ 2)⁻¹) (uIcc (0 : ℝ) 1) := by
      refine ContinuousOn.inv₀ ?_ fun s hs => pow_ne_zero 2 (hw s hs)
      unfold zs
      fun_prop
    rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
    have hx1 : (x : ℂ) - z₁ ≠ 0 := by simpa [zs] using hw 1 (by simp)
    have hx2 : (x : ℂ) - z₂ ≠ 0 := by simpa [zs] using hw 0 (by simp)
    simp only [zs, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero]
    rw [show z₂ + (z₁ - z₂) = z₁ by ring]
    field_simp
    ring

theorem cont_phi {φ φ' : ℝ → ℂ} (hd : ∀ x, HasDerivAt φ (φ' x) x) : Continuous φ :=
  continuous_iff_continuousAt.2 fun x => (hd x).continuousAt

theorem norm_sameSide_le {φ φ' φ'' : ℝ → ℂ} {B₁ B₂ R : ℝ} (hR : 0 < R) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hd : ∀ x, HasDerivAt φ (φ' x) x) (hd' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (h1 : ∀ x, ‖φ' x‖ ≤ B₁) (h2 : ∀ x, ‖φ'' x‖ ≤ B₂)
    (hs : ∀ x, R ≤ |x| → φ x = 0) (hs' : ∀ x, R ≤ |x| → φ' x = 0)
    {z₁ z₂ : ℂ} (hz₁ : z₁.im < 0) (hz₂ : z₂.im < 0) :
    ‖∫ x in (-(2 * R))..(2 * R), φ x * (((x : ℂ) - z₁) * ((x : ℂ) - z₂))⁻¹‖ ≤
      B₁ * (4 + π + Real.log 3 + 8 * Real.log (1 + 2 * R * B₂ / B₁)) := by
  have hR2 : -(2 * R) ≤ 2 * R := by linarith
  have hφc := cont_phi hd
  have hφc' := cont_phi hd'
  set f : ℝ → ℝ → ℂ := fun x s => φ x * (((x : ℂ) - zs z₁ z₂ s) ^ 2)⁻¹ with hf
  have e1 : ∫ x in (-(2 * R))..(2 * R), φ x * (((x : ℂ) - z₁) * ((x : ℂ) - z₂))⁻¹ =
      ∫ x in (-(2 * R))..(2 * R), ∫ s in (0 : ℝ)..1, f x s := by
    refine integral_congr fun x _ => ?_
    rw [inv_mul_eq_integral hz₁ hz₂ x, ← intervalIntegral.integral_const_mul]
  have hcont : ContinuousOn (Function.uncurry f) (Icc (-(2 * R)) (2 * R) ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul (hφc.comp_continuousOn continuousOn_fst) ?_
    refine ContinuousOn.inv₀ ?_ ?_
    · unfold zs
      fun_prop
    · rintro ⟨x, s⟩ ⟨_, hs⟩
      exact pow_ne_zero 2 (sub_zs_ne hz₁ hz₂ x hs)
  have hint : IntegrableOn (Function.uncurry f) (Icc (-(2 * R)) (2 * R) ×ˢ Icc (0 : ℝ) 1) :=
    hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have e2 : ∫ x in (-(2 * R))..(2 * R), ∫ s in (0 : ℝ)..1, f x s =
      ∫ s in (0 : ℝ)..1, ∫ x in (-(2 * R))..(2 * R), f x s := by
    simp only [intervalIntegral.integral_of_le hR2, intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e3 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ x in (-(2 * R))..(2 * R), f x s =
      ∫ x in (-(2 * R))..(2 * R), φ' x / ((x : ℂ) - zs z₁ z₂ s) := by
    intro s hsI
    have hne := fun x => sub_zs_ne hz₁ hz₂ x hsI
    have hderiv : ∀ x ∈ uIcc (-(2 * R)) (2 * R), HasDerivAt
        (fun x : ℝ => -(φ x * ((x : ℂ) - zs z₁ z₂ s)⁻¹))
        (-(φ' x * ((x : ℂ) - zs z₁ z₂ s)⁻¹) + f x s) x := by
      intro x _
      have hl : HasDerivAt (fun x : ℝ => (x : ℂ) - zs z₁ z₂ s) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).sub_const (zs z₁ z₂ s)
      have hinv := (hasDerivAt_inv (hne x)).comp x hl
      have := ((hd x).mul hinv).neg
      convert this using 1
      simp only [Function.comp_apply, hf, mul_one]
      ring
    have hint2 : IntervalIntegrable (fun x => -(φ' x * ((x : ℂ) - zs z₁ z₂ s)⁻¹) + f x s) volume
        (-(2 * R)) (2 * R) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine (hφc'.mul ((continuous_ofReal.sub continuous_const).inv₀ hne)).neg.add ?_
      exact hφc.mul ((continuous_ofReal.sub continuous_const).pow 2 |>.inv₀
        fun x => pow_ne_zero 2 (hne x))
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint2
    have hb1 : φ (2 * R) = 0 := hs _ (by rw [abs_of_pos (by linarith)]; linarith)
    have hb2 : φ (-(2 * R)) = 0 := hs _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    rw [hb1, hb2] at hftc
    simp only [zero_mul, neg_zero, sub_self] at hftc
    rw [intervalIntegral.integral_add
      ((hφc'.mul ((continuous_ofReal.sub continuous_const).inv₀ hne)).neg.intervalIntegrable _ _)
      ((hφc.mul ((continuous_ofReal.sub continuous_const).pow 2 |>.inv₀
        fun x => pow_ne_zero 2 (hne x))).intervalIntegrable _ _), intervalIntegral.integral_neg]
      at hftc
    have : ∫ x in (-(2 * R))..(2 * R), f x s =
        ∫ x in (-(2 * R))..(2 * R), φ' x * ((x : ℂ) - zs z₁ z₂ s)⁻¹ := by
      linear_combination hftc
    rw [this]
    simp only [div_eq_mul_inv]
  rw [e1, e2]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖∫ x in (-(2 * R))..(2 * R), f x s‖ ≤
      B₁ * (4 + π + Real.log 3 + 8 * Real.log (1 + 2 * R * B₂ / B₁)) := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [e3 s (Ioc_subset_Icc_self hs)]
    exact norm_cauchy_le hR hB₁ hB₂ hd' h1 h2 hs' (zs_im_neg hz₁ hz₂ (Ioc_subset_Icc_self hs)).ne
  have := norm_integral_le_of_norm_le_const hbound
  simpa using this

theorem tendsto_one_sub_div (p : ℂ) :
    Tendsto (fun T : ℝ => (1 : ℂ) - p / (T : ℂ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun T : ℝ => ((T : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
    simpa using this
  have h : Tendsto (fun T : ℝ => p / (T : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h1.const_mul p
  simpa using h.const_sub (1 : ℂ)

theorem tendsto_neg_one_sub_div (p : ℂ) :
    Tendsto (fun T : ℝ => (-1 : ℂ) - p / (T : ℂ)) atTop (𝓝 (-1)) := by
  have := (tendsto_one_sub_div p).sub_const 2
  convert this using 2 <;> ring

theorem sub_eq_mul (p : ℂ) {T : ℝ} (hT : 0 < T) : (T : ℂ) - p = (T : ℂ) * (1 - p / (T : ℂ)) := by
  have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

theorem neg_sub_eq_mul (p : ℂ) {T : ℝ} (hT : 0 < T) :
    ((-T : ℝ) : ℂ) - p = (T : ℂ) * (-1 - p / (T : ℂ)) := by
  have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  field_simp

theorem tendsto_log_norm_diff (p : ℂ) :
    Tendsto (fun T : ℝ => Real.log ‖(T : ℂ) - p‖ - Real.log ‖((-T : ℝ) : ℂ) - p‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => Real.log ‖(1 : ℂ) - p / (T : ℂ)‖) atTop (𝓝 0) := by
    have hn : Tendsto (fun T : ℝ => ‖(1 : ℂ) - p / (T : ℂ)‖) atTop (𝓝 1) := by
      simpa using (tendsto_one_sub_div p).norm
    have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hn
    simpa using this
  have h2 : Tendsto (fun T : ℝ => Real.log ‖(-1 : ℂ) - p / (T : ℂ)‖) atTop (𝓝 0) := by
    have hn : Tendsto (fun T : ℝ => ‖(-1 : ℂ) - p / (T : ℂ)‖) atTop (𝓝 1) := by
      simpa using (tendsto_neg_one_sub_div p).norm
    have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hn
    simpa using this
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_one_sub_div p).eventually_ne one_ne_zero,
    (tendsto_neg_one_sub_div p).eventually_ne (by norm_num : (-1 : ℂ) ≠ 0)] with T hT ha hb
  have hTn : ‖(T : ℂ)‖ ≠ 0 := by simp [hT.ne']
  rw [sub_eq_mul p hT, neg_sub_eq_mul p hT, norm_mul, norm_mul,
    Real.log_mul hTn (norm_ne_zero_iff.2 ha), Real.log_mul hTn (norm_ne_zero_iff.2 hb)]
  ring

theorem tendsto_arg_sub (p : ℂ) : Tendsto (fun T : ℝ => arg ((T : ℂ) - p)) atTop (𝓝 0) := by
  have h := (continuousAt_arg one_mem_slitPlane).tendsto.comp (tendsto_one_sub_div p)
  rw [arg_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply]
  rw [sub_eq_mul p hT, arg_real_mul _ hT]

theorem im_neg_one_sub_div (p : ℂ) {T : ℝ} (hT : 0 < T) :
    ((-1 : ℂ) - p / (T : ℂ)).im = -(p.im / T) := by
  simp [Complex.div_ofReal_im]

theorem tendsto_arg_neg_sub_of_pos {p : ℂ} (hp : 0 < p.im) :
    Tendsto (fun T : ℝ => arg (((-T : ℝ) : ℂ) - p)) atTop (𝓝 (-π)) := by
  have hw : Tendsto (fun T : ℝ => (-1 : ℂ) - p / (T : ℂ)) atTop (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_neg_one_sub_div p, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    show ((-1 : ℂ) - p / (T : ℂ)).im < 0
    rw [im_neg_one_sub_div p hT]
    have := div_pos hp hT
    linarith
  have h := (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (by norm_num : (-1 : ℂ).re < 0)
    (by simp)).comp hw
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply]
  rw [neg_sub_eq_mul p hT, arg_real_mul _ hT]

theorem tendsto_arg_neg_sub_of_neg {p : ℂ} (hp : p.im < 0) :
    Tendsto (fun T : ℝ => arg (((-T : ℝ) : ℂ) - p)) atTop (𝓝 π) := by
  have hw : Tendsto (fun T : ℝ => (-1 : ℂ) - p / (T : ℂ)) atTop (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_neg_one_sub_div p, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    show 0 ≤ ((-1 : ℂ) - p / (T : ℂ)).im
    rw [im_neg_one_sub_div p hT]
    have := div_neg_of_neg_of_pos hp hT
    linarith
  have h := (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by norm_num : (-1 : ℂ).re < 0)
    (by simp)).comp hw
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply]
  rw [neg_sub_eq_mul p hT, arg_real_mul _ hT]

theorem log_eq_parts (w : ℂ) : Complex.log w = (Real.log ‖w‖ : ℂ) + (arg w : ℂ) * I := rfl

theorem tendsto_log_diff_pos {p : ℂ} (hp : 0 < p.im) :
    Tendsto (fun T : ℝ => Complex.log ((T : ℂ) - p) - Complex.log (((-T : ℝ) : ℂ) - p)) atTop
      (𝓝 (π * I)) := by
  have hr := (continuous_ofReal.tendsto 0).comp (tendsto_log_norm_diff p)
  have ha := (continuous_ofReal.tendsto _).comp ((tendsto_arg_sub p).sub (tendsto_arg_neg_sub_of_pos hp))
  have h := hr.add (ha.mul_const I)
  simp only [Function.comp_def, ofReal_zero, zero_add, zero_sub, neg_neg] at h
  refine h.congr fun T => ?_
  rw [log_eq_parts, log_eq_parts]
  push_cast
  ring

theorem tendsto_log_diff_neg {p : ℂ} (hp : p.im < 0) :
    Tendsto (fun T : ℝ => Complex.log ((T : ℂ) - p) - Complex.log (((-T : ℝ) : ℂ) - p)) atTop
      (𝓝 (-(π * I))) := by
  have hr := (continuous_ofReal.tendsto 0).comp (tendsto_log_norm_diff p)
  have ha := (continuous_ofReal.tendsto _).comp ((tendsto_arg_sub p).sub (tendsto_arg_neg_sub_of_neg hp))
  have h := hr.add (ha.mul_const I)
  simp only [Function.comp_def, ofReal_zero, zero_add, zero_sub, ofReal_neg] at h
  refine (h.congr fun T => ?_).trans (by rw [neg_mul])
  rw [log_eq_parts, log_eq_parts]
  push_cast
  ring

theorem pf3 {a b c k n₀ n₁ : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hka : k ≠ a)
    (hkb : k ≠ b) (hkc : k ≠ c) :
    (n₀ + n₁ * k) / ((k - a) * (k - b) * (k - c)) =
      (n₀ + n₁ * a) / ((a - b) * (a - c)) * (k - a)⁻¹ +
        (n₀ + n₁ * b) / ((b - a) * (b - c)) * (k - b)⁻¹ +
        (n₀ + n₁ * c) / ((c - a) * (c - b)) * (k - c)⁻¹ := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hac
  have h3 := sub_ne_zero.2 hbc
  have h4 := sub_ne_zero.2 hka
  have h5 := sub_ne_zero.2 hkb
  have h6 := sub_ne_zero.2 hkc
  have h1' : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h2' : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have h3' : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  field_simp
  ring

theorem pf3_sum {a b c n₀ n₁ : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (n₀ + n₁ * a) / ((a - b) * (a - c)) + (n₀ + n₁ * b) / ((b - a) * (b - c)) +
      (n₀ + n₁ * c) / ((c - a) * (c - b)) = 0 := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hac
  have h3 := sub_ne_zero.2 hbc
  have h1' : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h2' : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have h3' : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  field_simp
  ring

theorem sq_add_sq_eq (k σ : ℂ) : k ^ 2 + σ ^ 2 = (k - I * σ) * (k - -(I * σ)) := by
  linear_combination σ ^ 2 * I_sq

def ratF (σ z n₀ n₁ : ℂ) (k : ℝ) : ℂ := (n₀ + n₁ * (k : ℂ)) / (((k : ℂ) ^ 2 + σ ^ 2) * ((k : ℂ) - z))

theorem norm_sub_Isig_ge (σ : ℂ) (k : ℝ) : σ.re ≤ ‖(k : ℂ) - I * σ‖ := by
  have h := Complex.abs_im_le_norm ((k : ℂ) - I * σ)
  have e : ((k : ℂ) - I * σ).im = -σ.re := by simp
  rw [e, abs_neg] at h
  exact (le_abs_self _).trans h

theorem norm_add_Isig_ge (σ : ℂ) (k : ℝ) : σ.re ≤ ‖(k : ℂ) - -(I * σ)‖ := by
  have h := Complex.abs_im_le_norm ((k : ℂ) - -(I * σ))
  have e : ((k : ℂ) - -(I * σ)).im = σ.re := by simp
  rw [e] at h
  exact (le_abs_self _).trans h

theorem norm_sub_ge_abs (w : ℂ) (k : ℝ) : |k| - ‖w‖ ≤ ‖(k : ℂ) - w‖ := by
  have := norm_sub_norm_le (k : ℂ) w
  simpa [Complex.norm_real, Real.norm_eq_abs] using this

theorem norm_sq_add_ge {σ : ℂ} (hσ : 0 < σ.re) (k : ℝ) :
    min (1 / 4) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2)) * (1 + k ^ 2) ≤ ‖(k : ℂ) ^ 2 + σ ^ 2‖ := by
  rw [sq_add_sq_eq, norm_mul]
  have ha := norm_sub_Isig_ge σ k
  have hb := norm_add_Isig_ge σ k
  have hs : ‖I * σ‖ = ‖σ‖ := by simp
  have hc := norm_sub_ge_abs (I * σ) k
  have hd := norm_sub_ge_abs (-(I * σ)) k
  rw [hs] at hc
  rw [norm_neg, hs] at hd
  have hn := norm_nonneg σ
  rcases le_or_gt (2 * ‖σ‖ + 1) |k| with hk | hk
  · have e1 : (|k| + 1) / 2 ≤ ‖(k : ℂ) - I * σ‖ := by linarith
    have e2 : (|k| + 1) / 2 ≤ ‖(k : ℂ) - -(I * σ)‖ := by linarith
    have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
    calc min (1 / 4) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2)) * (1 + k ^ 2) ≤ 1 / 4 * (1 + k ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ ((|k| + 1) / 2) * ((|k| + 1) / 2) := by rw [hk2]; nlinarith [abs_nonneg k]
      _ ≤ _ := mul_le_mul e1 e2 (by positivity) (norm_nonneg _)
  · have hk2 : 1 + k ^ 2 ≤ 1 + (2 * ‖σ‖ + 1) ^ 2 := by
      have : k ^ 2 ≤ (2 * ‖σ‖ + 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk.le 2
      linarith
    have hpos : 0 < 1 + (2 * ‖σ‖ + 1) ^ 2 := by positivity
    calc min (1 / 4) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2)) * (1 + k ^ 2) ≤
          σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2) * (1 + k ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ σ.re ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          exact mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)
      _ = σ.re * σ.re := sq _
      _ ≤ _ := mul_le_mul ha hb hσ.le (norm_nonneg _)

theorem integrable_ratF {σ z : ℂ} (hσ : 0 < σ.re) (hz : z.im < 0) (n₀ n₁ : ℂ) :
    Integrable (ratF σ z n₀ n₁) := by
  set c₀ := min (1 / 4) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2))
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hγ : 0 < |z.im| := abs_pos.2 hz.ne
  set N := ‖n₀‖ / |z.im| + ‖n₁‖ * (1 + ‖z‖ / |z.im|)
  have hzne : ∀ k : ℝ, (k : ℂ) - z ≠ 0 := sub_ne hz.ne
  have hσne : ∀ k : ℝ, (k : ℂ) ^ 2 + σ ^ 2 ≠ 0 := fun k h => by
    have := norm_sq_add_ge hσ k
    rw [h, norm_zero] at this
    nlinarith [sq_nonneg k]
  have hcont : Continuous (ratF σ z n₀ n₁) := by
    unfold ratF
    refine Continuous.div (by fun_prop) (by fun_prop) fun k => mul_ne_zero (hσne k) (hzne k)
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (N / c₀))
    hcont.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  have hγk : |z.im| ≤ ‖(k : ℂ) - z‖ := abs_im_le_norm_sub k z
  have hdk : 0 < ‖(k : ℂ) - z‖ := hγ.trans_le hγk
  have hnum : ‖n₀ + n₁ * (k : ℂ)‖ / ‖(k : ℂ) - z‖ ≤ N := by
    rw [div_le_iff₀ hdk]
    have hk : ‖(k : ℂ)‖ ≤ ‖(k : ℂ) - z‖ + ‖z‖ := by
      have := norm_sub_norm_le (k : ℂ) z
      linarith
    calc ‖n₀ + n₁ * (k : ℂ)‖ ≤ ‖n₀‖ + ‖n₁‖ * ‖(k : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ‖n₀‖ + ‖n₁‖ * (‖(k : ℂ) - z‖ + ‖z‖) := by gcongr
      _ ≤ N * ‖(k : ℂ) - z‖ := by
          have e1 : ‖n₀‖ ≤ ‖n₀‖ / |z.im| * ‖(k : ℂ) - z‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
            exact mul_le_mul_of_nonneg_left hγk (norm_nonneg _)
          have e2 : ‖z‖ ≤ ‖z‖ / |z.im| * ‖(k : ℂ) - z‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
            exact mul_le_mul_of_nonneg_left hγk (norm_nonneg _)
          have hn1 := norm_nonneg n₁
          simp only [N]
          nlinarith
  have hden := norm_sq_add_ge hσ k
  unfold ratF
  rw [norm_div, norm_mul]
  have hp1 : 0 < 1 + k ^ 2 := by positivity
  have hq : 0 < ‖(k : ℂ) ^ 2 + σ ^ 2‖ := lt_of_lt_of_le (by positivity) hden
  rw [div_le_iff₀ (mul_pos hq hdk)]
  have h1 := (div_le_iff₀ hdk).1 hnum
  calc ‖n₀ + n₁ * (k : ℂ)‖ ≤ N * ‖(k : ℂ) - z‖ := h1
    _ = N / c₀ * (1 + k ^ 2)⁻¹ * (c₀ * (1 + k ^ 2)) * ‖(k : ℂ) - z‖ := by
        field_simp
    _ ≤ N / c₀ * (1 + k ^ 2)⁻¹ * ‖(k : ℂ) ^ 2 + σ ^ 2‖ * ‖(k : ℂ) - z‖ := by
        have : 0 ≤ N / c₀ * (1 + k ^ 2)⁻¹ := by
          have : 0 ≤ N := by positivity
          positivity
        gcongr
    _ = _ := by ring

theorem integral_lin_res {σ z : ℂ} (hσ : 0 < σ.re) (hz : z.im < 0) (hne : -(I * σ) ≠ z)
    (n₀ n₁ : ℂ) :
    ∫ k : ℝ, ratF σ z n₀ n₁ k = π * (n₀ + n₁ * (I * σ)) / (σ * (I * σ - z)) := by
  set a := I * σ with ha
  set b := -(I * σ) with hb
  have ha_im : 0 < a.im := by simp [ha, hσ]
  have hb_im : b.im < 0 := by simp [hb, hσ]
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; simp at hσ
  have hab : a ≠ b := fun h => by
    have := congrArg Complex.im h; linarith
  have hac : a ≠ z := fun h => by
    have := congrArg Complex.im h; linarith
  have hbc : b ≠ z := hne
  set c₁ := (n₀ + n₁ * a) / ((a - b) * (a - z))
  set c₂ := (n₀ + n₁ * b) / ((b - a) * (b - z))
  set c₃ := (n₀ + n₁ * z) / ((z - a) * (z - b))
  have hsum : c₁ + c₂ + c₃ = 0 := pf3_sum hab hac hbc
  have hpf : ∀ k : ℝ, ratF σ z n₀ n₁ k =
      c₁ * ((k : ℂ) - a)⁻¹ + c₂ * ((k : ℂ) - b)⁻¹ + c₃ * ((k : ℂ) - z)⁻¹ := by
    intro k
    unfold ratF
    rw [sq_add_sq_eq]
    exact pf3 hab hac hbc (fun h => (sub_ne ha_im.ne' k) (by rw [h, sub_self]))
      (fun h => (sub_ne hb_im.ne k) (by rw [h, sub_self]))
      (fun h => (sub_ne hz.ne k) (by rw [h, sub_self]))
  have hfin : ∀ T : ℝ, ∫ k in (-T)..T, ratF σ z n₀ n₁ k =
      c₁ * (Complex.log ((T : ℂ) - a) - Complex.log (((-T : ℝ) : ℂ) - a)) +
        c₂ * (Complex.log ((T : ℂ) - b) - Complex.log (((-T : ℝ) : ℂ) - b)) +
        c₃ * (Complex.log ((T : ℂ) - z) - Complex.log (((-T : ℝ) : ℂ) - z)) := by
    intro T
    have i1 := (continuous_const.mul (continuous_inv_sub ha_im.ne') : Continuous fun k : ℝ => c₁ * ((k : ℂ) - a)⁻¹).intervalIntegrable (μ := volume) (-T) T
    have i2 := (continuous_const.mul (continuous_inv_sub hb_im.ne) : Continuous fun k : ℝ => c₂ * ((k : ℂ) - b)⁻¹).intervalIntegrable (μ := volume) (-T) T
    have i3 := (continuous_const.mul (continuous_inv_sub hz.ne) : Continuous fun k : ℝ => c₃ * ((k : ℂ) - z)⁻¹).intervalIntegrable (μ := volume) (-T) T
    rw [intervalIntegral.integral_congr (fun k _ => hpf k), intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_sub ha_im.ne', integral_inv_sub hb_im.ne, integral_inv_sub hz.ne]
  have hlim : Tendsto (fun T : ℝ => ∫ k in (-T)..T, ratF σ z n₀ n₁ k) atTop
      (𝓝 (c₁ * (π * I) + c₂ * (-(π * I)) + c₃ * (-(π * I)))) := by
    simp only [hfin]
    exact (((tendsto_log_diff_pos ha_im).const_mul c₁).add
      ((tendsto_log_diff_neg hb_im).const_mul c₂)).add ((tendsto_log_diff_neg hz).const_mul c₃)
  have hint := intervalIntegral_tendsto_integral (integrable_ratF hσ hz n₀ n₁)
    tendsto_neg_atTop_atBot tendsto_id
  have huniq := tendsto_nhds_unique hint hlim
  rw [huniq]
  have hc₂₃ : c₂ + c₃ = -c₁ := by linear_combination hsum
  have e : c₁ * (π * I) + c₂ * (-(π * I)) + c₃ * (-(π * I)) = 2 * π * I * c₁ := by
    linear_combination (-(π * I)) * hc₂₃
  rw [e]
  have hab' : a - b = 2 * I * σ := by rw [ha, hb]; ring
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hac' : a - z ≠ 0 := sub_ne_zero.2 hac
  simp only [c₁]
  rw [hab']
  field_simp

theorem norm_ratF_le {σ z : ℂ} (hσ : 0 < σ.re) (hz : z.im < 0) (n₀ n₁ : ℂ) (k : ℝ) :
    ‖ratF σ z n₀ n₁ k‖ ≤ (‖n₀‖ / |z.im| + ‖n₁‖ * (1 + ‖z‖ / |z.im|)) /
      min (1 / 4) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2)) * (1 + k ^ 2)⁻¹ := by
  set c₀ := min (1 / 4) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2))
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hγ : 0 < |z.im| := abs_pos.2 hz.ne
  set N := ‖n₀‖ / |z.im| + ‖n₁‖ * (1 + ‖z‖ / |z.im|)
  have hγk : |z.im| ≤ ‖(k : ℂ) - z‖ := abs_im_le_norm_sub k z
  have hdk : 0 < ‖(k : ℂ) - z‖ := hγ.trans_le hγk
  have hnum : ‖n₀ + n₁ * (k : ℂ)‖ ≤ N * ‖(k : ℂ) - z‖ := by
    have hk : ‖(k : ℂ)‖ ≤ ‖(k : ℂ) - z‖ + ‖z‖ := by
      have := norm_sub_norm_le (k : ℂ) z
      linarith
    calc ‖n₀ + n₁ * (k : ℂ)‖ ≤ ‖n₀‖ + ‖n₁‖ * ‖(k : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ‖n₀‖ + ‖n₁‖ * (‖(k : ℂ) - z‖ + ‖z‖) := by gcongr
      _ ≤ N * ‖(k : ℂ) - z‖ := by
          have e1 : ‖n₀‖ ≤ ‖n₀‖ / |z.im| * ‖(k : ℂ) - z‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
            exact mul_le_mul_of_nonneg_left hγk (norm_nonneg _)
          have e2 : ‖z‖ ≤ ‖z‖ / |z.im| * ‖(k : ℂ) - z‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
            exact mul_le_mul_of_nonneg_left hγk (norm_nonneg _)
          have hn1 := norm_nonneg n₁
          simp only [N]
          nlinarith
  have hden := norm_sq_add_ge hσ k
  unfold ratF
  rw [norm_div, norm_mul]
  have hp1 : 0 < 1 + k ^ 2 := by positivity
  have hq : 0 < ‖(k : ℂ) ^ 2 + σ ^ 2‖ := lt_of_lt_of_le (by positivity) hden
  rw [div_le_iff₀ (mul_pos hq hdk)]
  have hN : 0 ≤ N := by positivity
  calc ‖n₀ + n₁ * (k : ℂ)‖ ≤ N * ‖(k : ℂ) - z‖ := hnum
    _ = N / c₀ * (1 + k ^ 2)⁻¹ * (c₀ * (1 + k ^ 2)) * ‖(k : ℂ) - z‖ := by
        field_simp
    _ ≤ N / c₀ * (1 + k ^ 2)⁻¹ * ‖(k : ℂ) ^ 2 + σ ^ 2‖ * ‖(k : ℂ) - z‖ := by
        have : 0 ≤ N / c₀ * (1 + k ^ 2)⁻¹ := by positivity
        gcongr
    _ = _ := by ring

theorem continuous_ratF_z {σ : ℂ} (hσ : 0 < σ.re) (n₀ n₁ : ℂ) (k : ℝ) {z₀ : ℂ} (hz : z₀.im < 0) :
    ContinuousAt (fun z => ratF σ z n₀ n₁ k) z₀ := by
  unfold ratF
  have hσne : (k : ℂ) ^ 2 + σ ^ 2 ≠ 0 := fun h => by
    have := norm_sq_add_ge hσ k
    rw [h, norm_zero] at this
    have : 0 < min (1 / 4 : ℝ) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2)) * (1 + k ^ 2) :=
      mul_pos (lt_min (by norm_num) (by positivity)) (by positivity)
    linarith
  exact continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    (mul_ne_zero hσne (sub_ne hz.ne k))

theorem integral_lin_res' {σ z : ℂ} (hσ : 0 < σ.re) (hz : z.im < 0) (n₀ n₁ : ℂ) :
    ∫ k : ℝ, ratF σ z n₀ n₁ k = π * (n₀ + n₁ * (I * σ)) / (σ * (I * σ - z)) := by
  by_cases hne : -(I * σ) ≠ z
  · exact integral_lin_res hσ hz hne n₀ n₁
  push_neg at hne
  set zn : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hzn_im : ∀ n, (zn n).im = z.im := fun n => by simp [zn]
  have hzn_ne : ∀ n, -(I * σ) ≠ zn n := fun n h => by
    rw [hne] at h
    have h3 : (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) = 0 := by
      have h' : z = z + (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) := h
      linear_combination -h'
    have h4 : (1 / ((n : ℝ) + 1) : ℝ) = 0 := by exact_mod_cast h3
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hzn_lim : Tendsto zn atTop (𝓝 z) := by
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [zn] using (tendsto_const_nhds (x := z)).add this
  have hval : ∀ n, ∫ k : ℝ, ratF σ (zn n) n₀ n₁ k =
      π * (n₀ + n₁ * (I * σ)) / (σ * (I * σ - zn n)) := fun n =>
    integral_lin_res hσ (by rw [hzn_im]; exact hz) (hzn_ne n) n₀ n₁

  set c₀ := min (1 / 4) (σ.re ^ 2 / (1 + (2 * ‖σ‖ + 1) ^ 2))
  set N := ‖n₀‖ / |z.im| + ‖n₁‖ * (1 + (‖z‖ + 1) / |z.im|)
  have hγ : 0 < |z.im| := abs_pos.2 hz.ne
  have hbound : ∀ n, ∀ᵐ k : ℝ, ‖ratF σ (zn n) n₀ n₁ k‖ ≤ N / c₀ * (1 + k ^ 2)⁻¹ := by
    intro n
    refine Eventually.of_forall fun k => (norm_ratF_le hσ (by rw [hzn_im]; exact hz) n₀ n₁ k).trans ?_
    rw [hzn_im]
    have hzz : ‖zn n‖ ≤ ‖z‖ + 1 := by
      simp only [zn]
      refine (norm_add_le _ _).trans ?_
      have : ‖(((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [div_le_one (by positivity)]
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      linarith
    have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
    have : ‖n₀‖ / |z.im| + ‖n₁‖ * (1 + ‖zn n‖ / |z.im|) ≤ N := by
      simp only [N]
      have := div_le_div_of_nonneg_right hzz hγ.le
      have := norm_nonneg n₁
      nlinarith
    gcongr
  have hlimL : Tendsto (fun n => ∫ k : ℝ, ratF σ (zn n) n₀ n₁ k) atTop
      (𝓝 (∫ k : ℝ, ratF σ z n₀ n₁ k)) := by
    refine tendsto_integral_of_dominated_convergence (fun k => N / c₀ * (1 + k ^ 2)⁻¹)
      (fun n => (integrable_ratF hσ (by rw [hzn_im]; exact hz) n₀ n₁).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul _) hbound (Eventually.of_forall fun k => ?_)
    exact (continuous_ratF_z hσ n₀ n₁ k hz).tendsto.comp hzn_lim
  have hdne : σ * (I * σ - z) ≠ 0 := by
    have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; simp at hσ
    refine mul_ne_zero hσ0 (sub_ne_zero.2 fun h => ?_)
    have := congrArg Complex.im h
    simp at this
    linarith
  have hlimR : Tendsto (fun n => π * (n₀ + n₁ * (I * σ)) / (σ * (I * σ - zn n))) atTop
      (𝓝 (π * (n₀ + n₁ * (I * σ)) / (σ * (I * σ - z)))) := by
    refine tendsto_const_nhds.div ?_ hdne
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hzn_lim)
  exact tendsto_nhds_unique (hlimL.congr hval) hlimR

theorem norm_cauchy_le_int {ψ ψ' : ℝ → ℂ} {B₀ B₁ R : ℝ} (hR : 0 < R) (hB₀ : 0 < B₀) (hB₁ : 0 < B₁)
    (hd : ∀ x, HasDerivAt ψ (ψ' x) x) (h0 : ∀ x, ‖ψ x‖ ≤ B₀) (h1 : ∀ x, ‖ψ' x‖ ≤ B₁)
    {z : ℂ} (hz : z.im ≠ 0) (hzr : |z.re| ≤ R) :
    ‖∫ x in (-(2 * R))..(2 * R), ψ x / ((x : ℂ) - z)‖ ≤
      B₀ * (4 + π + Real.log 3 + 8 * Real.log (1 + 2 * R * B₁ / B₀)) := by
  set x₀ := z.re
  have hlip : ∀ x y, ‖ψ x - ψ y‖ ≤ B₁ * |x - y| := by
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := ψ) (s := univ) (C := B₁)
      (fun x _ => (hd x).differentiableAt) (fun x _ => by rw [(hd x).deriv]; exact h1 x)
      convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using h
  have hcψ : Continuous ψ := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogM : 0 ≤ Real.log (1 + 2 * R * B₁ / B₀) := Real.log_nonneg (by
    have : 0 ≤ 2 * R * B₁ / B₀ := by positivity
    linarith)
  have hR2 : -(2 * R) ≤ 2 * R := by linarith
  have hmaj : ∀ x, ‖(ψ x - ψ x₀) / ((x : ℂ) - z)‖ ≤ 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) := by
    intro x
    have hd0 : 0 < ‖(x : ℂ) - z‖ := norm_pos_iff.2 (sub_ne hz x)
    rw [norm_div]
    refine majorant_le hB₀ hB₁ (norm_nonneg _) (abs_nonneg _) ?_ (hlip x x₀) (abs_le_norm_sub x z) hd0
    calc ‖ψ x - ψ x₀‖ ≤ ‖ψ x‖ + ‖ψ x₀‖ := norm_sub_le _ _
      _ ≤ 2 * B₀ := by linarith [h0 x, h0 x₀]
  have hint_sub : IntervalIntegrable (fun x : ℝ => (ψ x - ψ x₀) / ((x : ℂ) - z)) volume
      (-(2 * R)) (2 * R) :=
    ((hcψ.sub continuous_const).div (continuous_ofReal.sub continuous_const)
      fun x => sub_ne hz x).intervalIntegrable _ _
  have hmajc : Continuous fun x => 4 * B₀ * B₁ / (B₁ * |x - x₀| + 2 * B₀) := by
    refine continuous_const.div (by fun_prop) fun x => ?_
    have := abs_nonneg (x - x₀); positivity
  have hA : ‖∫ x in (-(2 * R))..(2 * R), (ψ x - ψ x₀) / ((x : ℂ) - z)‖ ≤
      8 * B₀ * Real.log (1 + 2 * R * B₁ / B₀) :=
    (norm_integral_le_of_norm_le hR2 (Eventually.of_forall fun x _ => hmaj x)
      (hmajc.intervalIntegrable _ _)).trans (integral_majorant_le hB₀ hB₁ hR (by linarith))
  have hsplit : ∫ x in (-(2 * R))..(2 * R), ψ x / ((x : ℂ) - z) =
      (∫ x in (-(2 * R))..(2 * R), (ψ x - ψ x₀) / ((x : ℂ) - z)) +
        ψ x₀ * ∫ x in (-(2 * R))..(2 * R), ((x : ℂ) - z)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_sub
      ((continuous_const.mul (continuous_inv_sub hz)).intervalIntegrable _ _)]
    refine integral_congr fun x _ => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hsplit, integral_inv_sub hz]
  refine (norm_add_le _ _).trans ?_
  have hB : ‖ψ x₀ * (Complex.log (((2 * R : ℝ) : ℂ) - z) - Complex.log (((-(2 * R) : ℝ) : ℂ) - z))‖ ≤
      B₀ * (π + Real.log 3) := by
    rw [norm_mul]
    refine mul_le_mul (h0 x₀) ?_ (norm_nonneg _) hB₀.le
    refine (norm_log_sub_log_le hz _ _).trans ?_
    have hr := abs_le.1 hzr
    have ea := norm_sub_sq (2 * R) z
    have eb := norm_sub_sq (-(2 * R)) z
    have pa : 0 < ‖((2 * R : ℝ) : ℂ) - z‖ := norm_pos_iff.2 (sub_ne hz _)
    have pb : 0 < ‖((-(2 * R) : ℝ) : ℂ) - z‖ := norm_pos_iff.2 (sub_ne hz _)
    have q1 : (2 * R - x₀) ^ 2 ≤ 9 * (-(2 * R) - x₀) ^ 2 := by nlinarith
    have q2 : (-(2 * R) - x₀) ^ 2 ≤ 9 * (2 * R - x₀) ^ 2 := by nlinarith
    have hy := sq_nonneg z.im
    have := log_ratio_le pa pb (by nlinarith) (by nlinarith)
    linarith
  calc _ ≤ 8 * B₀ * Real.log (1 + 2 * R * B₁ / B₀) + B₀ * (π + Real.log 3) := add_le_add hA hB
    _ ≤ _ := by nlinarith [hB₀.le]

theorem norm_sameSide_le_int {φ φ' φ'' : ℝ → ℂ} {B₀ B₁ B₂ R : ℝ} (hR : 0 < R) (hB₀ : 0 ≤ B₀)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hd' : ∀ x, HasDerivAt φ' (φ'' x) x) (h0 : ∀ x, ‖φ x‖ ≤ B₀) (h1 : ∀ x, ‖φ' x‖ ≤ B₁)
    (h2 : ∀ x, ‖φ'' x‖ ≤ B₂) {z₁ z₂ : ℂ} (hz₁ : z₁.im < 0) (hz₂ : z₂.im < 0)
    (hr₁ : |z₁.re| ≤ R) (hr₂ : |z₂.re| ≤ R) :
    ‖∫ x in (-(2 * R))..(2 * R), φ x * (((x : ℂ) - z₁) * ((x : ℂ) - z₂))⁻¹‖ ≤
      2 * B₀ / R + B₁ * (4 + π + Real.log 3 + 8 * Real.log (1 + 2 * R * B₂ / B₁)) := by
  have hR2 : -(2 * R) ≤ 2 * R := by linarith
  have hφc := cont_phi hd
  have hφc' := cont_phi hd'
  set f : ℝ → ℝ → ℂ := fun x s => φ x * (((x : ℂ) - zs z₁ z₂ s) ^ 2)⁻¹ with hf
  have e1 : ∫ x in (-(2 * R))..(2 * R), φ x * (((x : ℂ) - z₁) * ((x : ℂ) - z₂))⁻¹ =
      ∫ x in (-(2 * R))..(2 * R), ∫ s in (0 : ℝ)..1, f x s := by
    refine integral_congr fun x _ => ?_
    rw [inv_mul_eq_integral hz₁ hz₂ x, ← intervalIntegral.integral_const_mul]
  have hcont : ContinuousOn (Function.uncurry f) (Icc (-(2 * R)) (2 * R) ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul (hφc.comp_continuousOn continuousOn_fst) ?_
    refine ContinuousOn.inv₀ ?_ ?_
    · unfold zs
      fun_prop
    · rintro ⟨x, s⟩ ⟨_, hs⟩
      exact pow_ne_zero 2 (sub_zs_ne hz₁ hz₂ x hs)
  have hint : IntegrableOn (Function.uncurry f) (Icc (-(2 * R)) (2 * R) ×ˢ Icc (0 : ℝ) 1) :=
    hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have e2 : ∫ x in (-(2 * R))..(2 * R), ∫ s in (0 : ℝ)..1, f x s =
      ∫ s in (0 : ℝ)..1, ∫ x in (-(2 * R))..(2 * R), f x s := by
    simp only [intervalIntegral.integral_of_le hR2, intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

  have hzr : ∀ s ∈ Icc (0 : ℝ) 1, |(zs z₁ z₂ s).re| ≤ R := by
    intro s hs
    have e : (zs z₁ z₂ s).re = (1 - s) * z₂.re + s * z₁.re := by simp [zs]; ring
    rw [e]
    have a1 := abs_le.1 hr₁
    have a2 := abs_le.1 hr₂
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  have e3 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ x in (-(2 * R))..(2 * R), f x s =
      (-(φ (2 * R) * (((2 * R : ℝ) : ℂ) - zs z₁ z₂ s)⁻¹) +
        φ (-(2 * R)) * (((-(2 * R) : ℝ) : ℂ) - zs z₁ z₂ s)⁻¹) +
      ∫ x in (-(2 * R))..(2 * R), φ' x / ((x : ℂ) - zs z₁ z₂ s) := by
    intro s hsI
    have hne := fun x => sub_zs_ne hz₁ hz₂ x hsI
    have hderiv : ∀ x ∈ uIcc (-(2 * R)) (2 * R), HasDerivAt
        (fun x : ℝ => -(φ x * ((x : ℂ) - zs z₁ z₂ s)⁻¹))
        (-(φ' x * ((x : ℂ) - zs z₁ z₂ s)⁻¹) + f x s) x := by
      intro x _
      have hl : HasDerivAt (fun x : ℝ => (x : ℂ) - zs z₁ z₂ s) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).sub_const (zs z₁ z₂ s)
      have hinv := (hasDerivAt_inv (hne x)).comp x hl
      have := ((hd x).mul hinv).neg
      convert this using 1
      simp only [Function.comp_apply, hf, mul_one]
      ring
    have hint2 : IntervalIntegrable (fun x => -(φ' x * ((x : ℂ) - zs z₁ z₂ s)⁻¹) + f x s) volume
        (-(2 * R)) (2 * R) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine (hφc'.mul ((continuous_ofReal.sub continuous_const).inv₀ hne)).neg.add ?_
      exact hφc.mul ((continuous_ofReal.sub continuous_const).pow 2 |>.inv₀
        fun x => pow_ne_zero 2 (hne x))
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint2
    rw [intervalIntegral.integral_add
      ((hφc'.mul ((continuous_ofReal.sub continuous_const).inv₀ hne)).neg.intervalIntegrable _ _)
      ((hφc.mul ((continuous_ofReal.sub continuous_const).pow 2 |>.inv₀
        fun x => pow_ne_zero 2 (hne x))).intervalIntegrable _ _), intervalIntegral.integral_neg]
      at hftc
    simp only [div_eq_mul_inv]
    linear_combination hftc
  rw [e1, e2]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖∫ x in (-(2 * R))..(2 * R), f x s‖ ≤
      2 * B₀ / R + B₁ * (4 + π + Real.log 3 + 8 * Real.log (1 + 2 * R * B₂ / B₁)) := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hsI := Ioc_subset_Icc_self hs
    rw [e3 s hsI]
    have hzs := hzr s hsI
    have hzim := (zs_im_neg hz₁ hz₂ hsI).ne
    obtain ⟨hza, hzb⟩ := abs_le.1 hzs
    have hb1 : R ≤ ‖((2 * R : ℝ) : ℂ) - zs z₁ z₂ s‖ := by
      refine le_trans ?_ (abs_le_norm_sub _ _)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hb2 : R ≤ ‖((-(2 * R) : ℝ) : ℂ) - zs z₁ z₂ s‖ := by
      refine le_trans ?_ (abs_le_norm_sub _ _)
      rw [abs_of_nonpos (by linarith)]; linarith
    have hbd : ‖-(φ (2 * R) * (((2 * R : ℝ) : ℂ) - zs z₁ z₂ s)⁻¹) +
        φ (-(2 * R)) * (((-(2 * R) : ℝ) : ℂ) - zs z₁ z₂ s)⁻¹‖ ≤ 2 * B₀ / R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul, norm_inv, norm_inv]
      have t1 : ‖φ (2 * R)‖ * ‖((2 * R : ℝ) : ℂ) - zs z₁ z₂ s‖⁻¹ ≤ B₀ / R := by
        rw [← div_eq_mul_inv]; exact div_le_div₀ hB₀ (h0 _) hR hb1
      have t2 : ‖φ (-(2 * R))‖ * ‖((-(2 * R) : ℝ) : ℂ) - zs z₁ z₂ s‖⁻¹ ≤ B₀ / R := by
        rw [← div_eq_mul_inv]; exact div_le_div₀ hB₀ (h0 _) hR hb2
      have : 2 * B₀ / R = B₀ / R + B₀ / R := by ring
      linarith
    refine (norm_add_le _ _).trans (add_le_add hbd ?_)
    exact norm_cauchy_le_int hR hB₁ hB₂ hd' h1 h2 hzim hzs
  have := norm_integral_le_of_norm_le_const hbound
  simpa using this

end

end Title1DPinchCauchy
end SevenGaps
end Gravity
end RecognitionPhysics
