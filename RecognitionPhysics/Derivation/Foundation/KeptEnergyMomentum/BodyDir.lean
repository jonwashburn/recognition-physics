import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BodyIso

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

theorem bd_lim_eq {f : ℝ → ℝ} {a b : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 a)) (e : a = b) : Tendsto f (𝓝[>] 0) (𝓝 b) :=
  e ▸ h

theorem bd_half (c : ℝ) : Tendsto (fun s : ℝ => Real.sin (s * c / 2) / s) (𝓝[>] 0) (𝓝 (c / 2)) :=
  slope_lim (hd_sin2 c) (by simp)

theorem bd_quarter (c : ℝ) : Tendsto (fun s : ℝ => Real.sin (s * c / 4) / s) (𝓝[>] 0) (𝓝 (c / 4)) := by
  have h := slope_lim (hd_sin2 (c / 2)) (by simp)
  refine bd_lim_eq (h.congr (fun s => ?_)) (by ring)
  congr 2
  ring

theorem bd_full (c : ℝ) : Tendsto (fun s : ℝ => Real.sin (s * c) / s) (𝓝[>] 0) (𝓝 c) := by
  have h := slope_lim (hd_sin2 (2 * c)) (by simp)
  refine bd_lim_eq (h.congr (fun s => ?_)) (by ring)
  congr 2
  ring

theorem bd_cos (c : ℝ) : Tendsto (fun s : ℝ => Real.cos (s * c / 2)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun s : ℝ => Real.cos (s * c / 2)) := by fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  simp

theorem bd_cos_full (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have e : x = 2 * (x / 2) := by ring
  conv_lhs => rw [e]
  rw [Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (x / 2)
  linarith

def bdSA2 (k : Fin 3 → ℝ) : ℝ := A0 k ^ 2 + A1 k ^ 2 + A2 k ^ 2

def bdSAS (k : Fin 3 → ℝ) : ℝ := A0 k * Real.sin (k 0) + A1 k * Real.sin (k 1) + A2 k * Real.sin (k 2)

def bdSS2 (k : Fin 3 → ℝ) : ℝ := Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2

theorem bd_disp_parts (m : ℝ) (k : Fin 3 → ℝ)
    (hroot : (-20 - 4 * m) * u0 m ^ 2 + (-32 - 8 * m) * u0 m + ((m + 6) ^ 2 + 16) = 0) :
    dispersion m k (u0 m) =
      u0 m ^ 2 * (-4 * (3 - cosSum k) + 16 * bdSA2 k) +
        u0 m * (-(8 * m + 32) * (cosProd k - 1) - 8 * (3 - cosSum k) * cosProd k + 8 * bdSAS k) +
        (2 * (m + 6) * (3 - cosSum k) + (3 - cosSum k) ^ 2 + 16 * (cosProd k - 1) * (cosProd k + 1) + bdSS2 k) := by
  rw [disp_eq]
  unfold qa qb qc bdSA2 bdSAS bdSS2
  linear_combination hroot

theorem bd_sig (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => (3 - cosSum (fun a => s * n a)) / s ^ 2) (𝓝[>] 0)
      (𝓝 ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) / 2)) := by
  have L := ((((bd_half (n 0)).pow 2).add ((bd_half (n 1)).pow 2)).add ((bd_half (n 2)).pow 2)).const_mul 2
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [cosSum]
  rw [bd_cos_full (s * n 0), bd_cos_full (s * n 1), bd_cos_full (s * n 2)]
  ring

theorem bd_sig0 (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => 3 - cosSum (fun a => s * n a)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun s : ℝ => 3 - cosSum (fun a => s * n a)) := by
    simp only [cosSum]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  norm_num [cosSum]

theorem bd_pi (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => (cosProd (fun a => s * n a) - 1) / s ^ 2) (𝓝[>] 0)
      (𝓝 (-(n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) / 8)) := by
  have L := ((((bd_quarter (n 0)).pow 2).const_mul (-2)).add
    ((((bd_quarter (n 1)).pow 2).mul (bd_cos (n 0))).const_mul (-2))).add
    ((((bd_quarter (n 2)).pow 2).mul ((bd_cos (n 0)).mul (bd_cos (n 1)))).const_mul (-2))
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [cosProd]
  have h0 := cos_half_sub_one (s * n 0)
  have h1 := cos_half_sub_one (s * n 1)
  have h2 := cos_half_sub_one (s * n 2)
  have num : Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) - 1 =
      -2 * Real.sin (s * n 0 / 4) ^ 2 - 2 * Real.cos (s * n 0 / 2) * Real.sin (s * n 1 / 4) ^ 2 -
        2 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.sin (s * n 2 / 4) ^ 2 := by
    linear_combination h0 + Real.cos (s * n 0 / 2) * h1 + Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * h2
  rw [num]
  ring

theorem bd_pi1 (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => cosProd (fun a => s * n a)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun s : ℝ => cosProd (fun a => s * n a)) := by
    simp only [cosProd]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  norm_num [cosProd]

theorem bd_a2 (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => bdSA2 (fun a => s * n a) / s ^ 2) (𝓝[>] 0) (𝓝 ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) / 4)) := by
  have L := ((((bd_half (n 0)).pow 2).mul (((bd_cos (n 1)).mul (bd_cos (n 2))).pow 2)).add
    (((bd_half (n 1)).pow 2).mul (((bd_cos (n 0)).mul (bd_cos (n 2))).pow 2))).add
    (((bd_half (n 2)).pow 2).mul (((bd_cos (n 0)).mul (bd_cos (n 1))).pow 2))
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [bdSA2, A0, A1, A2]
  ring

theorem bd_as (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => bdSAS (fun a => s * n a) / s ^ 2) (𝓝[>] 0) (𝓝 ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) / 2)) := by
  have L := ((((bd_half (n 0)).mul ((bd_cos (n 1)).mul (bd_cos (n 2)))).mul (bd_full (n 0))).add
    (((bd_half (n 1)).mul ((bd_cos (n 0)).mul (bd_cos (n 2)))).mul (bd_full (n 1)))).add
    (((bd_half (n 2)).mul ((bd_cos (n 0)).mul (bd_cos (n 1)))).mul (bd_full (n 2)))
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [bdSAS, A0, A1, A2]
  ring

theorem bd_s2 (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => bdSS2 (fun a => s * n a) / s ^ 2) (𝓝[>] 0) (𝓝 (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) := by
  have L := (((bd_full (n 0)).pow 2).add ((bd_full (n 1)).pow 2)).add ((bd_full (n 2)).pow 2)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [bdSS2]
  ring

theorem bd_zero (n : Fin 3 → ℝ) : (fun a : Fin 3 => (0 : ℝ) * n a) = ![0, 0, 0] := by
  funext a
  fin_cases a <;> simp

theorem body_dir (m : ℝ) (hm : 0 < m) (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => ((2 * waveRate m (fun a => s * n a)) ^ 2 - (2 * waveRate m ![0, 0, 0]) ^ 2) / s ^ 2) (𝓝[>] 0)
      (𝓝 (bodyV m)) := by
  have hroot : (-20 - 4 * m) * u0 m ^ 2 + (-32 - 8 * m) * u0 m + ((m + 6) ^ 2 + 16) = 0 := by
    have h0 := root_zero m (by linarith) ![0, 0, 0]
    rw [disp_eq, qa_axis_zero, qb_axis_zero, qc_axis_zero] at h0
    exact h0
  refine body_general m hm (fun s a => s * n a) (fun s => s ^ 2) (fun s hs => pow_pos hs 2) ?_ ?_ ?_ ?_
  · exact bd_lim_eq (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) (by norm_num)
  · have X1 := bd_sig n
    have X2 := bd_a2 n
    have X3 := bd_pi n
    have X4 := bd_as n
    have X5 := bd_s2 n
    have P := bd_pi1 n
    have Sg := bd_sig0 n
    have L := ((((X1.const_mul (-4)).add (X2.const_mul 16)).const_mul (u0 m ^ 2)).add
      ((((X3.const_mul (-(8 * m + 32))).sub ((X1.mul P).const_mul 8)).add (X4.const_mul 8)).const_mul (u0 m))).add
      ((((X1.const_mul (2 * (m + 6))).add (Sg.mul X1)).add ((X3.mul (P.add_const 1)).const_mul 16)).add X5)
    refine bd_lim_eq (L.congr' ?_) ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      rw [bd_disp_parts m _ hroot]
      ring
    · rw [hn]
      ring
  · have h : Continuous (fun s : ℝ => qa m (fun a => s * n a)) := by
      simp only [qa, cosSum, A0, A1, A2]
      fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    show qa m (fun a => 0 * n a) = _
    rw [bd_zero, qa_axis_zero]
  · have h : Continuous (fun s : ℝ => qb m (fun a => s * n a)) := by
      simp only [qb, cosSum, cosProd, A0, A1, A2]
      fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    show qb m (fun a => 0 * n a) = _
    rw [bd_zero, qb_axis_zero]

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
