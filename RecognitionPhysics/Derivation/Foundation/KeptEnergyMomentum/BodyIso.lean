import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BodySize

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

theorem body_general (m : ℝ) (hm : 0 < m) (k : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ)
    (hg0 : ∀ s : ℝ, 0 < s → 0 < g s) (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hD1 : Tendsto (fun s => dispersion m (k s) (u0 m) / g s) (𝓝[>] 0)
      (𝓝 (2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3))))
    (hqa : Tendsto (fun s => qa m (k s)) (𝓝[>] 0) (𝓝 (-20 - 4 * m)))
    (hqb : Tendsto (fun s => qb m (k s)) (𝓝[>] 0) (𝓝 (-32 - 8 * m))) :
    Tendsto (fun s => ((2 * waveRate m (k s)) ^ 2 - (2 * waveRate m ![0, 0, 0]) ^ 2) / g s) (𝓝[>] 0) (𝓝 (bodyV m)) := by
  have hu1 := u0_gt_one m hm
  have hm3 : -3 < m := by linarith
  have hfac : ∀ s : ℝ, dispersion m (k s) (u0 m) =
      (qa m (k s) * (u0 m + upperRoot m (k s)) + qb m (k s)) * (u0 m - upperRoot m (k s)) := by
    intro s
    obtain ⟨-, -, hf⟩ := factors_explicit m hm3 (k s)
    rw [hf, vieta m hm3 (k s)]
    ring
  have hden : ∀ s : ℝ, qa m (k s) * (u0 m + upperRoot m (k s)) + qb m (k s) ≤ -(2 * (12 + 4 * m)) := by
    intro s
    obtain ⟨hl, -, -⟩ := factors_explicit m hm3 (k s)
    have hqa' := qa_le m (k s)
    rw [vieta m hm3 (k s)]
    have e : qa m (k s) * (u0 m + upperRoot m (k s)) + -(qa m (k s) * (lowerRoot m (k s) + upperRoot m (k s))) =
        qa m (k s) * (u0 m - lowerRoot m (k s)) := by ring
    rw [e]
    have h2 : 2 ≤ u0 m - lowerRoot m (k s) := by linarith
    have h12 : 0 < 12 + 4 * m := by linarith
    nlinarith
  have h12 : 0 < 2 * (12 + 4 * m) := by linarith
  have hdisp0 : Tendsto (fun s => dispersion m (k s) (u0 m)) (𝓝[>] 0) (𝓝 0) := by
    have := hD1.mul hg
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := (hg0 s hs).ne'
    field_simp
  have hu : Tendsto (fun s => upperRoot m (k s)) (𝓝[>] 0) (𝓝 (u0 m)) := by
    have hb : Tendsto (fun s => |dispersion m (k s) (u0 m)| / (2 * (12 + 4 * m))) (𝓝[>] 0) (𝓝 0) := by
      have := (hdisp0.abs).div_const (2 * (12 + 4 * m))
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) hb
    rw [Real.norm_eq_abs, hfac s, abs_mul, le_div_iff₀ h12]
    have hd := hden s
    have habs : 2 * (12 + 4 * m) ≤ |qa m (k s) * (u0 m + upperRoot m (k s)) + qb m (k s)| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hm2 := mul_le_mul_of_nonneg_left habs (abs_nonneg (u0 m - upperRoot m (k s)))
    rw [abs_sub_comm (upperRoot m (k s)) (u0 m)]
    linarith
  have hD : Tendsto (fun s => qa m (k s) * (u0 m + upperRoot m (k s)) + qb m (k s)) (𝓝[>] 0)
      (𝓝 (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m))) := by
    have := (hqa.mul ((tendsto_const_nhds (x := u0 m)).add hu)).add hqb
    have e : (-20 - 4 * m) * (u0 m + u0 m) + (-32 - 8 * m) = 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) := by ring
    rw [e] at this
    exact this
  have hD0 : 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) ≠ 0 := by nlinarith
  have hRS : Tendsto (fun s => (upperRoot m (k s) - u0 m) / g s) (𝓝[>] 0)
      (𝓝 (-(2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)))) := by
    have L := (hD1.div hD hD0).neg
    have e : -((2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m))) =
        -(2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)) := by ring
    rw [e] at L
    refine L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hgs := (hg0 s hs).ne'
    have hdk := hden s
    have hdk0 : qa m (k s) * (u0 m + upperRoot m (k s)) + qb m (k s) ≠ 0 := by linarith
    simp only [Pi.div_apply]
    rw [hfac s]
    field_simp
    ring

  have hN : 0 < 2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3) := by nlinarith
  have hDn : 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) < 0 := by nlinarith
  have hu2pos : 0 < -(2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3)) / (2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)) :=
    div_pos_of_neg_of_neg (by linarith) hDn
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), upperRoot m (k s) ≠ u0 m := by
    have := hRS.eventually (lt_mem_nhds hu2pos)
    filter_upwards [this] with s hs
    intro heq
    rw [heq, sub_self, zero_div] at hs
    exact lt_irrefl _ hs
  have hu' : Tendsto (fun s => upperRoot m (k s)) (𝓝[>] 0) (𝓝[≠] (u0 m)) := tendsto_nhdsWithin_iff.2 ⟨hu, hne⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (G_hasDerivAt (u0 m) hu1)).comp hu'
  have L := hslope.mul hRS
  unfold bodyV
  refine L.congr' ?_
  filter_upwards [hne, self_mem_nhdsWithin] with s hne' hs
  have hgs := (hg0 s hs).ne'
  have hsub : upperRoot m (k s) - u0 m ≠ 0 := sub_ne_zero.2 hne'
  simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul]
  unfold waveRate
  unfold u0 at hsub ⊢
  field_simp
  ring

theorem qa_diag_m (m s : ℝ) :
    qa m ![s, s, s] = -20 - 4 * m + 24 * Real.sin (s / 2) ^ 2 * (2 * Real.cos (s / 2) ^ 4 - 1) := by
  have hs := Real.sin_sq_add_cos_sq (s / 2)
  have h3 : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  simp only [qa, cosSum, A0, A1, A2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  rw [h3]
  linear_combination 24 * hs

theorem qb_diag_m (m s : ℝ) : qb m ![s, s, s] = -(32 + 8 * m) * Real.cos (s / 2) ^ 3 := by
  have hs := Real.sin_sq_add_cos_sq (s / 2)
  have h2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by rw [← Real.sin_two_mul]; ring_nf
  have h3 : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  simp only [qb, cosSum, cosProd, A0, A1, A2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [h2, h3]
  linear_combination 48 * Real.cos (s / 2) ^ 3 * hs

theorem qc_diag_m (m s : ℝ) :
    qc m ![s, s, s] = (m + 6) ^ 2 + 16 + Real.sin (s / 2) ^ 2 * (12 * m + 56 + 36 * Real.sin (s / 2) ^ 2 -
      16 * Real.cos (s / 2) ^ 4 - 4 * Real.cos (s / 2) ^ 2) := by
  have hs := Real.sin_sq_add_cos_sq (s / 2)
  have h2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by rw [← Real.sin_two_mul]; ring_nf
  have h3 : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  simp only [qc, cosSum, cosProd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  rw [h2, h3]
  linear_combination 4 * (4 * Real.cos (s / 2) ^ 4 + 13 * Real.cos (s / 2) ^ 2 - 3 * m - 9 * Real.sin (s / 2) ^ 2 - 23) * hs

theorem cos_half_sub_one (s : ℝ) : Real.cos (s / 2) - 1 = -2 * Real.sin (s / 4) ^ 2 := by
  have e : s / 2 = 2 * (s / 4) := by ring
  rw [e, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (s / 4)
  linarith

theorem body_diag (m : ℝ) (hm : 0 < m) :
    Tendsto (fun s : ℝ => ((2 * waveRate m ![s, s, s]) ^ 2 - (2 * waveRate m ![0, 0, 0]) ^ 2) / (3 * s ^ 2)) (𝓝[>] 0)
      (𝓝 (bodyV m)) := by
  have hroot : (-20 - 4 * m) * u0 m ^ 2 + (-32 - 8 * m) * u0 m + ((m + 6) ^ 2 + 16) = 0 := by
    have h0 := root_zero m (by linarith) ![0, 0, 0]
    rw [disp_eq, qa_axis_zero, qb_axis_zero, qc_axis_zero] at h0
    exact h0
  have hc : Tendsto (fun s : ℝ => Real.cos (s / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun s : ℝ => Real.cos (s / 2)) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hsn : Tendsto (fun s : ℝ => Real.sin (s / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => Real.sin (s / 2)) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hs2 := sin_half_ratio.pow 2
  have hs4 := sin_quarter_ratio.pow 2
  refine body_general m hm (fun s => ![s, s, s]) (fun s => 3 * s ^ 2) (fun s hs => by positivity) ?_ ?_ ?_ ?_
  · have h : Continuous (fun s : ℝ => 3 * s ^ 2) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  ·
    have La := (hs2.mul (((hc.pow 4).const_mul 2).sub_const 1)).const_mul (8 * u0 m ^ 2)
    have Lb := (hs4.mul ((hc.pow 2).add (hc.add (tendsto_const_nhds (x := (1 : ℝ)))))).const_mul ((32 + 8 * m) * 2 / 3 * u0 m)
    have Lc := (hs2.mul ((((tendsto_const_nhds (x := 12 * m + 56)).add ((hsn.pow 2).const_mul 36)).sub
      ((hc.pow 4).const_mul 16)).sub ((hc.pow 2).const_mul 4))).div_const 3
    have L := (La.add Lb).add Lc
    have ev : 8 * u0 m ^ 2 * ((1 / 2) ^ 2 * (2 * 1 ^ 4 - 1)) + (32 + 8 * m) * 2 / 3 * u0 m * ((1 / 4) ^ 2 * (1 ^ 2 + (1 + 1))) +
        (1 / 2) ^ 2 * (12 * m + 56 + 36 * 0 ^ 2 - 16 * 1 ^ 4 - 4 * 1 ^ 2) / 3 = 2 * u0 m ^ 2 + (m + 4) * u0 m + (m + 3) := by
      ring
    rw [ev] at L
    refine L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
    rw [disp_eq, qa_diag_m, qb_diag_m, qc_diag_m]
    have hcs := cos_half_sub_one s
    have hc3 : Real.cos (s / 2) ^ 3 = 1 + (Real.cos (s / 2) - 1) * (Real.cos (s / 2) ^ 2 + Real.cos (s / 2) + 1) := by ring
    rw [hc3, hcs]
    field_simp
    linear_combination (-1 : ℝ) * hroot
  · refine Tendsto.congr (fun s => (qa_diag_m m s).symm) ?_
    have h : Continuous (fun s : ℝ => -20 - 4 * m + 24 * Real.sin (s / 2) ^ 2 * (2 * Real.cos (s / 2) ^ 4 - 1)) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simp only [zero_div, Real.sin_zero, Real.cos_zero] at this
    rw [show (-20 - 4 * m + 24 * (0 : ℝ) ^ 2 * (2 * 1 ^ 4 - 1)) = -20 - 4 * m by ring] at this
    exact this
  · refine Tendsto.congr (fun s => (qb_diag_m m s).symm) ?_
    have h : Continuous (fun s : ℝ => -(32 + 8 * m) * Real.cos (s / 2) ^ 3) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simp only [zero_div, Real.cos_zero] at this
    rw [show -(32 + 8 * m) * (1 : ℝ) ^ 3 = -32 - 8 * m by ring] at this
    exact this

theorem body_iso (m : ℝ) (hm : 0 < m) :
    Tendsto (fun κ : ℝ => ((2 * waveRate m ![κ, 0, 0]) ^ 2 - (2 * waveRate m ![0, 0, 0]) ^ 2) / κ ^ 2) (𝓝[>] 0)
        (𝓝 (bodyV m)) ∧
      Tendsto (fun s : ℝ => ((2 * waveRate m ![s, s, s]) ^ 2 - (2 * waveRate m ![0, 0, 0]) ^ 2) / (3 * s ^ 2)) (𝓝[>] 0)
        (𝓝 (bodyV m)) :=
  ⟨body_speed_limit m hm, body_diag m hm⟩

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
