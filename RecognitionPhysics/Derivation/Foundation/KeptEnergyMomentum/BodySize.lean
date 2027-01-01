import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BodySpeed

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

def padeP (z : ℝ) : ℝ := (z - 1) * (z + 5) / (4 * z + 2)

theorem gap_deriv (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y => padeP y - Real.log y) (4 * (y - 1) ^ 3 / (y * (4 * y + 2) ^ 2)) y := by
  have h42 : 4 * y + 2 ≠ 0 := by linarith
  have hq := (((hasDerivAt_id' y).sub_const 1).mul ((hasDerivAt_id' y).add_const 5)).div
    (((hasDerivAt_id' y).const_mul 4).add_const 2) h42
  have hlog := Real.hasDerivAt_log hy.ne'
  refine (hq.sub hlog).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem gap_upper (z : ℝ) (hz : 1 ≤ z) : padeP z - Real.log z ≤ (z - 1) ^ 4 / 36 := by
  let g : ℝ → ℝ := fun s => (s - 1) ^ 4 / 36 - (padeP s - Real.log s)
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt g (4 * (s - 1) ^ 3 / 36 - 4 * (s - 1) ^ 3 / (s * (4 * s + 2) ^ 2)) s := by
    intro s hs
    have h1 := (((hasDerivAt_id' s).sub_const 1).pow 4).div_const 36
    refine (h1.sub (gap_deriv s hs)).congr_deriv ?_
    push_cast
    ring
  have hmono : MonotoneOn g (Set.Ici 1) := by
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
      have hK : 36 ≤ y * (4 * y + 2) ^ 2 := by nlinarith
      have hK0 : 0 < y * (4 * y + 2) ^ 2 := by positivity
      have : 4 * (y - 1) ^ 3 / (y * (4 * y + 2) ^ 2) ≤ 4 * (y - 1) ^ 3 / 36 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hK
      linarith
  have h1 := hmono (Set.left_mem_Ici) (Set.mem_Ici.2 hz) hz
  simp only [g, padeP, sub_self, zero_mul, zero_div, Real.log_one] at h1
  unfold padeP
  norm_num at h1
  linarith

theorem gap_lower (z : ℝ) (hz : 1 ≤ z) : (z - 1) ^ 4 / (z * (4 * z + 2) ^ 2) ≤ padeP z - Real.log z := by
  set K := z * (4 * z + 2) ^ 2 with hKdef
  have hK0 : 0 < K := by rw [hKdef]; positivity
  let g : ℝ → ℝ := fun s => (padeP s - Real.log s) - (s - 1) ^ 4 / K
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt g (4 * (s - 1) ^ 3 / (s * (4 * s + 2) ^ 2) - 4 * (s - 1) ^ 3 / K) s := by
    intro s hs
    have h1 := (((hasDerivAt_id' s).sub_const 1).pow 4).div_const K
    refine ((gap_deriv s hs).sub h1).congr_deriv ?_
    push_cast
    ring
  have hmono : MonotoneOn g (Set.Icc 1 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 z) ?_ ?_ ?_
    · intro y hy
      exact (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd y (by linarith [hy.1])).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy1 : 1 < y := hy.1
      have hyz : y < z := hy.2
      rw [(hd y (by linarith)).deriv]
      have h3 : 0 ≤ (y - 1) ^ 3 := pow_nonneg (by linarith) 3
      have hs0 : 0 < y * (4 * y + 2) ^ 2 := by positivity
      have hsK : y * (4 * y + 2) ^ 2 ≤ K := by
        rw [hKdef]
        have h1 : (4 * y + 2) ^ 2 ≤ (4 * z + 2) ^ 2 := by nlinarith
        nlinarith [mul_le_mul hyz.le h1 (by positivity) (by linarith)]
      have : 4 * (y - 1) ^ 3 / K ≤ 4 * (y - 1) ^ 3 / (y * (4 * y + 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hs0 hsK
      linarith
  have h1 := hmono (Set.left_mem_Icc.2 hz) (Set.right_mem_Icc.2 hz) hz
  simp only [g, padeP, sub_self, zero_mul, zero_div, Real.log_one] at h1
  unfold padeP
  norm_num at h1
  linarith

def sizeQ (z : ℝ) : ℝ :=
  (z ^ 3 + 6 * z ^ 2 + 9 * z + 5) / (z * (z + 1) * (z + 2) * (2 * z + 1) * (z ^ 2 + 4 * z + 1))

def sizeW (z : ℝ) : ℝ :=
  2 * (z ^ 5 + 7 * z ^ 4 + 8 * z ^ 3 + 2 * z ^ 2 - z + 1) / (z * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1))

theorem one_sub_PR (z : ℝ) (hz : 1 < z) : 1 - padeP z * bodyR z = (z - 1) ^ 3 * sizeQ z := by
  unfold padeP bodyR sizeQ
  have h1 : z - 1 ≠ 0 := by linarith
  have h2 : z ≠ 0 := by linarith
  have h3 : z + 1 ≠ 0 := by linarith
  have h4 : z + 2 ≠ 0 := by linarith
  have h5 : 2 * z + 1 ≠ 0 := by linarith
  have h6 : z ^ 2 + 4 * z + 1 ≠ 0 := by nlinarith
  have h7 : 4 * z + 2 ≠ 0 := by linarith
  field_simp
  ring

theorem w_R (z : ℝ) (hz : 1 < z) : (z - 1) * bodyR z = sizeW z := by
  unfold bodyR sizeW
  have h1 : z - 1 ≠ 0 := by linarith
  have h2 : z ≠ 0 := by linarith
  have h3 : z + 1 ≠ 0 := by linarith
  have h4 : z + 2 ≠ 0 := by linarith
  have h6 : z ^ 2 + 4 * z + 1 ≠ 0 := by nlinarith
  field_simp

theorem log_ratio : Tendsto (fun z : ℝ => Real.log z / (z - 1)) (𝓝[>] 1) (𝓝 1) := by
  have hd := Real.hasDerivAt_log (one_ne_zero)
  rw [hasDerivAt_iff_tendsto_slope, inv_one] at hd
  refine (hd.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [slope, Real.log_one, div_eq_inv_mul]

theorem size_lim_z : Tendsto (fun z : ℝ => (1 - Real.log z * bodyR z) / (2 * Real.log z) ^ 3) (𝓝[>] 1) (𝓝 (1 / 36)) := by
  have hQ : Tendsto sizeQ (𝓝[>] 1) (𝓝 (7 / 36)) := by
    have hc : ContinuousAt sizeQ 1 := by
      unfold sizeQ
      fun_prop (disch := norm_num)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    have e : sizeQ 1 = 7 / 36 := by unfold sizeQ; norm_num
    rwa [e] at this
  have hW : Tendsto sizeW (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt sizeW 1 := by
      unfold sizeW
      fun_prop (disch := norm_num)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    have e : sizeW 1 = 1 := by unfold sizeW; norm_num
    rwa [e] at this
  have hlo : Tendsto (fun z : ℝ => 1 / (z * (4 * z + 2) ^ 2)) (𝓝[>] 1) (𝓝 (1 / 36)) := by
    have hc : ContinuousAt (fun z : ℝ => 1 / (z * (4 * z + 2) ^ 2)) 1 := by fun_prop (disch := norm_num)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    norm_num at this
    norm_num
    exact this
  have hh : Tendsto (fun z : ℝ => (padeP z - Real.log z) / (z - 1) ^ 4) (𝓝[>] 1) (𝓝 (1 / 36)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz1 : 1 < z := hz
      have h4 : 0 < (z - 1) ^ 4 := pow_pos (by linarith) 4
      rw [le_div_iff₀ h4]
      have := gap_lower z hz1.le
      have e : (z - 1) ^ 4 / (z * (4 * z + 2) ^ 2) = 1 / (z * (4 * z + 2) ^ 2) * (z - 1) ^ 4 := by ring
      linarith
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz1 : 1 < z := hz
      have h4 : 0 < (z - 1) ^ 4 := pow_pos (by linarith) 4
      rw [div_le_iff₀ h4]
      have := gap_upper z hz1.le
      linarith
  have L := (hQ.add (hh.mul hW)).div ((log_ratio.pow 3).const_mul 8) (by norm_num)
  have ev : (7 / 36 + 1 / 36 * 1) / (8 * 1 ^ 3) = (1 / 36 : ℝ) := by norm_num
  rw [ev] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : 1 < z := hz
  have hw : z - 1 ≠ 0 := by linarith
  have hL : Real.log z ≠ 0 := (Real.log_pos hz1).ne'
  have hQz : sizeQ z = (1 - padeP z * bodyR z) / (z - 1) ^ 3 := by
    rw [one_sub_PR z hz1]
    field_simp
  simp only [Pi.div_apply]
  rw [hQz, ← w_R z hz1]
  generalize padeP z = P
  generalize bodyR z = A
  generalize Real.log z = L at hL ⊢
  field_simp
  ring

theorem body_z (m : ℝ) (hm : 0 < m) :
    u0 m + Real.sqrt (u0 m ^ 2 - 1) = Real.sqrt (9 + m) - 2 ∧
      rate (u0 m) = Real.log (u0 m + Real.sqrt (u0 m ^ 2 - 1)) := by
  have hu1 := u0_gt_one m hm
  set u := u0 m with hudef
  set q := Real.sqrt (u ^ 2 - 1) with hqdef
  have hq0 : 0 < q := Real.sqrt_pos.2 (by nlinarith)
  set z := u + q with hzdef
  have hz1 : 1 < z := by linarith
  have hzinv : z * (u - q) = 1 := by
    rw [hzdef]
    have hq2 : q ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hz0 : z ≠ 0 := by linarith
  have hzi : z⁻¹ = u - q := by
    rw [← one_div, div_eq_iff hz0]
    nlinarith [hzinv]
  have hu_z : u = (z + z⁻¹) / 2 := by rw [hzi, hzdef]; ring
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
  refine ⟨?_, ?_⟩
  · have e : 9 + m = (z + 2) ^ 2 := by rw [hmz]; ring
    rw [e, Real.sqrt_sq (by linarith)]
    ring
  · unfold rate
    rw [abs_of_pos (by linarith), ← hqdef]

theorem body_size :
    Tendsto (fun m : ℝ => (1 - bodyV m) / (2 * rate (u0 m)) ^ 3) (𝓝[>] 0) (𝓝 (1 / 36)) := by
  have hz : Tendsto (fun m : ℝ => Real.sqrt (9 + m) - 2) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun m : ℝ => Real.sqrt (9 + m) - 2) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have e : Real.sqrt (9 + 0) - 2 = 1 := by
        rw [add_zero, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      rwa [e] at this
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have hm0 : 0 < m := hm
      show 1 < Real.sqrt (9 + m) - 2
      have : 3 < Real.sqrt (9 + m) := by
        rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      linarith
  refine (size_lim_z.comp hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm0 : 0 < m := hm
  obtain ⟨hzm, hrate⟩ := body_z m hm0
  obtain ⟨hV, -⟩ := bodyV_lt_one m hm0
  simp only [Function.comp_apply]
  rw [hV, hrate, hzm]

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
