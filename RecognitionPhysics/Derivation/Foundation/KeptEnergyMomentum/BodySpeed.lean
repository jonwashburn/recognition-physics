import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.DiagOrder

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

theorem body_axis_dispersion (m κ w : ℝ) :
    dispersion m ![κ, 0, 0] w = (-8 * Real.cos (κ / 2) ^ 2 - 4 * m - 12) * w ^ 2 - 8 * Real.cos (κ / 2) * (m + 4) * w +
      (m ^ 2 + 16 * m + 64 - 4 * Real.cos (κ / 2) ^ 2 * m - 12 * Real.cos (κ / 2) ^ 2) := by
  have hs := Real.sin_sq_add_cos_sq (κ / 2)
  have h2 : Real.sin κ = 2 * Real.sin (κ / 2) * Real.cos (κ / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have h3 : Real.cos κ = 2 * Real.cos (κ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  simp only [dispersion, cosProd, cosSum, A0, A1, A2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_mul, add_zero]
  rw [h2, h3]
  linear_combination (4 * (2 * w + Real.cos (κ / 2)) ^ 2) * hs

def u0 (m : ℝ) : ℝ := upperRoot m ![0, 0, 0]

theorem root_zero (m : ℝ) (hm : -3 < m) (k : Fin 3 → ℝ) : dispersion m k (upperRoot m k) = 0 := by
  obtain ⟨-, -, hf⟩ := factors_explicit m hm k
  rw [hf, sub_self, mul_zero]

theorem disp_shift (m : ℝ) (hm : -3 < m) (κ : ℝ) :
    dispersion m ![κ, 0, 0] (u0 m) = 8 * Real.sin (κ / 2) ^ 2 * u0 m ^ 2 - 8 * (m + 4) * (Real.cos (κ / 2) - 1) * u0 m +
      (4 * m + 12) * Real.sin (κ / 2) ^ 2 := by
  have h0 := root_zero m hm ![0, 0, 0]
  rw [body_axis_dispersion] at h0
  simp only [zero_div, Real.cos_zero] at h0
  have hs := Real.sin_sq_add_cos_sq (κ / 2)
  rw [body_axis_dispersion]
  unfold u0
  linear_combination h0 - (8 * upperRoot m ![0, 0, 0] ^ 2 + 4 * m + 12) * hs

theorem vieta (m : ℝ) (hm : -3 < m) (k : Fin 3 → ℝ) : qb m k = -(qa m k * (lowerRoot m k + upperRoot m k)) := by
  obtain ⟨-, -, hf⟩ := factors_explicit m hm k
  have h1 := hf 1
  have h2 := hf (-1)
  rw [disp_eq] at h1 h2
  linear_combination (h1 - h2) / 2

theorem qa_axis_cont (m : ℝ) : Continuous (fun κ : ℝ => qa m ![κ, 0, 0]) := by
  unfold qa cosSum A0 A1 A2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  fun_prop

theorem qb_axis_cont (m : ℝ) : Continuous (fun κ : ℝ => qb m ![κ, 0, 0]) := by
  unfold qb cosSum cosProd A0 A1 A2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  fun_prop

theorem qa_axis_zero (m : ℝ) : qa m ![0, 0, 0] = -20 - 4 * m := by
  simp [qa, cosSum, A0, A1, A2]
  ring

theorem qb_axis_zero (m : ℝ) : qb m ![0, 0, 0] = -32 - 8 * m := by
  simp [qb, cosSum, cosProd, A0, A1, A2]
  ring

theorem sin_half_ratio : Tendsto (fun κ : ℝ => Real.sin (κ / 2) / κ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := slope_lim (hd_sin2 1) (by simp)
  refine h.congr (fun κ => ?_)
  simp

theorem sin_quarter_ratio : Tendsto (fun κ : ℝ => Real.sin (κ / 4) / κ) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have h := slope_lim (hd_sin2 (1 / 2)) (by simp)
  have e : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  rw [e] at h
  refine h.congr (fun κ => ?_)
  congr 2
  ring

theorem disp_shift_lim (m : ℝ) (hm : -3 < m) :
    Tendsto (fun κ : ℝ => dispersion m ![κ, 0, 0] (u0 m) / κ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3))) := by
  have hs := sin_half_ratio.pow 2
  have hq := sin_quarter_ratio.pow 2
  have L := (((hs.const_mul (8 * u0 m ^ 2)).sub ((hq.const_mul (-2)).const_mul (8 * (m + 4) * u0 m))).add
    (hs.const_mul (4 * m + 12)))
  have ev : 8 * u0 m ^ 2 * (1 / 2) ^ 2 - 8 * (m + 4) * u0 m * (-2 * (1 / 4) ^ 2) + (4 * m + 12) * (1 / 2) ^ 2 =
      2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3) := by ring
  rw [ev] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hk : κ ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hκ)
  rw [disp_shift m hm κ]
  have hc : Real.cos (κ / 2) - 1 = -2 * Real.sin (κ / 4) ^ 2 := by
    have e : κ / 2 = 2 * (κ / 4) := by ring
    rw [e, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (κ / 4)
    linarith
  rw [hc]
  field_simp
  try ring

theorem root_shift (m : ℝ) (hm : -3 < m) :
    Tendsto (fun κ : ℝ => (upperRoot m ![κ, 0, 0] - u0 m) / κ ^ 2) (𝓝[>] 0)
      (𝓝 (-(2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)))) := by
  have hu1 : 1 ≤ u0 m := (factors_explicit m hm ![0, 0, 0]).2.1

  have hfac : ∀ κ : ℝ, dispersion m ![κ, 0, 0] (u0 m) =
      (qa m ![κ, 0, 0] * (u0 m + upperRoot m ![κ, 0, 0]) + qb m ![κ, 0, 0]) * (u0 m - upperRoot m ![κ, 0, 0]) := by
    intro κ
    obtain ⟨-, -, hf⟩ := factors_explicit m hm ![κ, 0, 0]
    rw [hf, vieta m hm ![κ, 0, 0]]
    ring
  have hden : ∀ κ : ℝ, qa m ![κ, 0, 0] * (u0 m + upperRoot m ![κ, 0, 0]) + qb m ![κ, 0, 0] ≤ -(2 * (12 + 4 * m)) := by
    intro κ
    obtain ⟨hl, -, -⟩ := factors_explicit m hm ![κ, 0, 0]
    have hqa := qa_le m ![κ, 0, 0]
    rw [vieta m hm ![κ, 0, 0]]
    have e : qa m ![κ, 0, 0] * (u0 m + upperRoot m ![κ, 0, 0]) + -(qa m ![κ, 0, 0] * (lowerRoot m ![κ, 0, 0] +
        upperRoot m ![κ, 0, 0])) = qa m ![κ, 0, 0] * (u0 m - lowerRoot m ![κ, 0, 0]) := by ring
    rw [e]
    have h2 : 2 ≤ u0 m - lowerRoot m ![κ, 0, 0] := by linarith
    have h12 : 0 < 12 + 4 * m := by linarith
    nlinarith

  have hdisp0 : Tendsto (fun κ : ℝ => dispersion m ![κ, 0, 0] (u0 m)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun κ : ℝ => 8 * Real.sin (κ / 2) ^ 2 * u0 m ^ 2 - 8 * (m + 4) * (Real.cos (κ / 2) - 1) * u0 m +
        (4 * m + 12) * Real.sin (κ / 2) ^ 2) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simp only [zero_div, Real.sin_zero, Real.cos_zero] at this
    norm_num at this
    exact this.congr (fun κ => (disp_shift m hm κ).symm)
  have h12 : 0 < 2 * (12 + 4 * m) := by linarith
  have hu : Tendsto (fun κ : ℝ => upperRoot m ![κ, 0, 0]) (𝓝[>] 0) (𝓝 (u0 m)) := by
    have hb : Tendsto (fun κ : ℝ => |dispersion m ![κ, 0, 0] (u0 m)| / (2 * (12 + 4 * m))) (𝓝[>] 0) (𝓝 0) := by
      have := (hdisp0.abs).div_const (2 * (12 + 4 * m))
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun κ => norm_nonneg _) (fun κ => ?_) hb
    rw [Real.norm_eq_abs, hfac κ, abs_mul, le_div_iff₀ h12]
    have hd := hden κ
    have habs : 2 * (12 + 4 * m) ≤ |qa m ![κ, 0, 0] * (u0 m + upperRoot m ![κ, 0, 0]) + qb m ![κ, 0, 0]| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hm2 := mul_le_mul_of_nonneg_left habs (abs_nonneg (u0 m - upperRoot m ![κ, 0, 0]))
    rw [abs_sub_comm (upperRoot m ![κ, 0, 0]) (u0 m)]
    linarith

  have hqa : Tendsto (fun κ : ℝ => qa m ![κ, 0, 0]) (𝓝[>] 0) (𝓝 (-20 - 4 * m)) := by
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) ((qa_axis_cont m).tendsto 0)
    rwa [qa_axis_zero] at this
  have hqb : Tendsto (fun κ : ℝ => qb m ![κ, 0, 0]) (𝓝[>] 0) (𝓝 (-32 - 8 * m)) := by
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) ((qb_axis_cont m).tendsto 0)
    rwa [qb_axis_zero] at this
  have hD : Tendsto (fun κ : ℝ => qa m ![κ, 0, 0] * (u0 m + upperRoot m ![κ, 0, 0]) + qb m ![κ, 0, 0]) (𝓝[>] 0)
      (𝓝 (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m))) := by
    have := (hqa.mul ((tendsto_const_nhds (x := u0 m)).add hu)).add hqb
    have e : (-20 - 4 * m) * (u0 m + u0 m) + (-32 - 8 * m) = 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) := by ring
    rw [e] at this
    exact this
  have hD0 : 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) ≠ 0 := by nlinarith
  have L := ((disp_shift_lim m hm).div hD hD0).neg
  have e : -((2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m))) =
      -(2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)) := by ring
  rw [e] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hk : κ ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hκ)
  have hdk := hden κ
  have hdk0 : qa m ![κ, 0, 0] * (u0 m + upperRoot m ![κ, 0, 0]) + qb m ![κ, 0, 0] ≠ 0 := by linarith
  simp only [Pi.div_apply]
  rw [hfac κ]
  field_simp
  ring

theorem qc_axis_zero (m : ℝ) : qc m ![0, 0, 0] = (m + 6) ^ 2 + 16 := by
  simp [qc, cosSum, cosProd]
  ring

theorem u0_gt_one (m : ℝ) (hm : 0 < m) : 1 < u0 m := by
  obtain ⟨hl, hu, hf⟩ := factors_explicit m (by linarith) ![0, 0, 0]
  have h1 := hf 1
  rw [disp_eq, qa_axis_zero, qb_axis_zero, qc_axis_zero] at h1
  unfold u0
  by_contra hle
  push_neg at hle
  have hm2 : 0 < m ^ 2 := by positivity
  have hq : -20 - 4 * m < 0 := by linarith
  have h1l : 0 < 1 - lowerRoot m ![0, 0, 0] := by linarith
  have h1u : 0 ≤ 1 - upperRoot m ![0, 0, 0] := by linarith
  have : (-20 - 4 * m) * (1 - lowerRoot m ![0, 0, 0]) * (1 - upperRoot m ![0, 0, 0]) ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hq.le h1l.le) h1u
    linarith
  nlinarith

theorem rate_hasDerivAt (r : ℝ) (h : 1 < r) : HasDerivAt rate (1 / Real.sqrt (r ^ 2 - 1)) r := by
  have hpos : 0 < r ^ 2 - 1 := by nlinarith
  have hs : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.2 hpos
  have hsq : HasDerivAt (fun y => Real.sqrt (y ^ 2 - 1)) (r / Real.sqrt (r ^ 2 - 1)) r := by
    have := ((hasDerivAt_pow 2 r).sub_const 1).sqrt hpos.ne'
    convert this using 1
    field_simp
    ring
  have hg := (hasDerivAt_id' r).add hsq
  have hgpos : 0 < r + Real.sqrt (r ^ 2 - 1) := by linarith
  have hl := hg.log hgpos.ne'
  have heq : rate =ᶠ[𝓝 r] (fun y => Real.log (y + Real.sqrt (y ^ 2 - 1))) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < r by linarith)] with y hy
    simp only [rate, abs_of_pos hy]
  refine (hl.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Pi.add_apply]
  field_simp
  ring

theorem G_hasDerivAt (r : ℝ) (h : 1 < r) :
    HasDerivAt (fun y => 4 * rate y ^ 2) (8 * rate r / Real.sqrt (r ^ 2 - 1)) r := by
  have := ((rate_hasDerivAt r h).pow 2).const_mul 4
  refine this.congr_deriv ?_
  norm_num
  ring

def bodyV (m : ℝ) : ℝ := 8 * rate (u0 m) / Real.sqrt (u0 m ^ 2 - 1) *
  (-(2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)))

theorem body_speed_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun κ : ℝ => ((2 * waveRate m ![κ, 0, 0]) ^ 2 - (2 * waveRate m ![0, 0, 0]) ^ 2) / κ ^ 2) (𝓝[>] 0)
      (𝓝 (bodyV m)) := by
  have hu1 := u0_gt_one m hm
  have hRS := root_shift m (by linarith)
  have hN : 0 < 2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3) := by nlinarith
  have hDn : 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) < 0 := by nlinarith
  have hu2pos : 0 < -(2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)) :=
    div_pos_of_neg_of_neg (by linarith) hDn
  have hk2 : Tendsto (fun κ : ℝ => κ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun κ : ℝ => κ ^ 2) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hu : Tendsto (fun κ : ℝ => upperRoot m ![κ, 0, 0]) (𝓝[>] 0) (𝓝 (u0 m)) := by
    have := (hRS.mul hk2).const_add (u0 m)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hk : κ ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hκ)
    field_simp
    ring
  have hne : ∀ᶠ κ in 𝓝[>] (0 : ℝ), upperRoot m ![κ, 0, 0] ≠ u0 m := by
    have := hRS.eventually (lt_mem_nhds hu2pos)
    filter_upwards [this] with κ hκ
    intro heq
    rw [heq, sub_self, zero_div] at hκ
    exact lt_irrefl _ hκ
  have hu' : Tendsto (fun κ : ℝ => upperRoot m ![κ, 0, 0]) (𝓝[>] 0) (𝓝[≠] (u0 m)) :=
    tendsto_nhdsWithin_iff.2 ⟨hu, hne⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (G_hasDerivAt (u0 m) hu1)).comp hu'
  have L := hslope.mul hRS
  unfold bodyV
  refine L.congr' ?_
  filter_upwards [hne, self_mem_nhdsWithin] with κ hne' hκ
  have hk : κ ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hκ)
  have hsub : upperRoot m ![κ, 0, 0] - u0 m ≠ 0 := sub_ne_zero.2 hne'
  simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul]
  unfold waveRate
  unfold u0 at hsub ⊢
  field_simp
  ring

theorem log_le_pade (z : ℝ) (hz : 1 ≤ z) : Real.log z ≤ (z - 1) * (z + 5) / (4 * z + 2) := by
  let h : ℝ → ℝ := fun y => (y - 1) * (y + 5) / (4 * y + 2) - Real.log y
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt h (4 * (y - 1) ^ 3 / (y * (4 * y + 2) ^ 2)) y := by
    intro y hy
    have h42 : 4 * y + 2 ≠ 0 := by linarith
    have hq := (((hasDerivAt_id' y).sub_const 1).mul ((hasDerivAt_id' y).add_const 5)).div
      (((hasDerivAt_id' y).const_mul 4).add_const 2) h42
    have hlog := Real.hasDerivAt_log hy.ne'
    refine (hq.sub hlog).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hmono : MonotoneOn h (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro y hy
      exact (hd y (by linarith [Set.mem_Ici.1 hy])).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y (by linarith [Set.mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy1 : 1 < y := Set.mem_Ioi.1 hy
      rw [(hd y (by linarith)).deriv]
      have h3 : 0 ≤ (y - 1) ^ 3 := pow_nonneg (by linarith) 3
      exact div_nonneg (mul_nonneg (by norm_num) h3) (mul_nonneg (by linarith) (sq_nonneg _))
  have h1 := hmono (Set.left_mem_Ici) (Set.mem_Ici.2 hz) hz
  simp only [h, sub_self, zero_mul, zero_div, Real.log_one] at h1
  linarith

def bodyR (z : ℝ) : ℝ :=
  2 * (z ^ 5 + 7 * z ^ 4 + 8 * z ^ 3 + 2 * z ^ 2 - z + 1) / (z * (z - 1) * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1))

set_option maxHeartbeats 400000 in

theorem bodyV_lt_one (m : ℝ) (hm : 0 < m) :
    bodyV m = Real.log (u0 m + Real.sqrt (u0 m ^ 2 - 1)) * bodyR (u0 m + Real.sqrt (u0 m ^ 2 - 1)) ∧ bodyV m < 1 := by
  have hu1 := u0_gt_one m hm
  set u := u0 m with hudef
  set q := Real.sqrt (u ^ 2 - 1) with hqdef
  have hq2 : q ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by nlinarith)
  set z := u + q with hzdef
  have hz1 : 1 < z := by linarith
  have hzinv : z * (u - q) = 1 := by rw [hzdef]; nlinarith
  have hz0 : z ≠ 0 := by linarith
  have hzi : z⁻¹ = u - q := by
    rw [← one_div, div_eq_iff hz0]
    nlinarith [hzinv]
  have hu_z : u = (z + z⁻¹) / 2 := by
    rw [hzi, hzdef]; ring
  have hq_z : q = (z - z⁻¹) / 2 := by
    rw [hzi, hzdef]; ring
  have hrate : rate u = Real.log z := by
    unfold rate
    rw [abs_of_pos (by linarith), ← hqdef]

  have hroot : (-20 - 4 * m) * u ^ 2 + (-32 - 8 * m) * u + ((m + 6) ^ 2 + 16) = 0 := by
    have h0 := root_zero m (by linarith) ![0, 0, 0]
    rw [disp_eq, qa_axis_zero, qb_axis_zero, qc_axis_zero] at h0
    exact h0
  have hfac : (m - (z + 5) * (z - 1)) * (m - (z⁻¹ + 5) * (z⁻¹ - 1)) = 0 := by
    rw [← hroot, hu_z]
    field_simp
    ring
  have hB : (z⁻¹ + 5) * (z⁻¹ - 1) < 0 := by
    have h1 : z⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz1
    have h2 : 0 < z⁻¹ := inv_pos.2 (by linarith)
    nlinarith
  have hmz : m = (z + 5) * (z - 1) := by
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · exfalso; linarith
  have hN2z : 2 * u ^ 2 + (m + 4) * u + (m + 3) = (z ^ 5 + 7 * z ^ 4 + 8 * z ^ 3 + 2 * z ^ 2 - z + 1) / (2 * z ^ 2) := by
    rw [hu_z, hmz]
    field_simp
    ring
  have hDz : 2 * (-20 - 4 * m) * u + (-32 - 8 * m) = -4 * ((z + 2) * (z ^ 2 + 4 * z + 1)) := by
    rw [hu_z, hmz]
    field_simp
    ring
  have hqz : q = (z ^ 2 - 1) / (2 * z) := by
    rw [hq_z]
    field_simp
  have hV : bodyV m = Real.log z * bodyR z := by
    unfold bodyV bodyR
    rw [← hudef, ← hqdef, hrate, hN2z, hDz, hqz]
    have hz1' : z - 1 ≠ 0 := by linarith
    have hz2 : z + 2 ≠ 0 := by linarith
    have hz3 : z ^ 2 + 4 * z + 1 ≠ 0 := by nlinarith
    have hz4 : z + 1 ≠ 0 := by linarith
    have hz5 : z ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  refine ⟨hV, ?_⟩
  rw [hV]
  have hlog := log_le_pade z hz1.le
  have hR : 0 < bodyR z := by
    unfold bodyR
    have : 0 < z ^ 5 + 7 * z ^ 4 + 8 * z ^ 3 + 2 * z ^ 2 - z + 1 := by nlinarith [pow_pos (by linarith : (0:ℝ) < z) 5]
    have : 0 < z * (z - 1) * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1) := by
      have : 0 < z - 1 := by linarith
      positivity
    positivity
  have hPR : (z - 1) * (z + 5) / (4 * z + 2) * bodyR z < 1 := by
    unfold bodyR
    have hz1p : 0 < z - 1 := by linarith
    have hzp : 0 < z := by linarith
    have hDpos : 0 < (4 * z + 2) * (z * (z - 1) * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1)) := by positivity
    rw [div_mul_div_comm, div_lt_one hDpos]
    have key : (4 * z + 2) * (z * (z - 1) * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1)) -
        (z - 1) * (z + 5) * (2 * (z ^ 5 + 7 * z ^ 4 + 8 * z ^ 3 + 2 * z ^ 2 - z + 1)) =
        2 * (z - 1) ^ 4 * (z ^ 3 + 6 * z ^ 2 + 9 * z + 5) := by ring
    have hpos : 0 < 2 * (z - 1) ^ 4 * (z ^ 3 + 6 * z ^ 2 + 9 * z + 5) := by positivity
    linarith
  calc Real.log z * bodyR z ≤ (z - 1) * (z + 5) / (4 * z + 2) * bodyR z := mul_le_mul_of_nonneg_right hlog hR.le
    _ < 1 := hPR

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
