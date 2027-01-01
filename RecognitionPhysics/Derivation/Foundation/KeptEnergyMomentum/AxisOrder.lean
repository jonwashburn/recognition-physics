import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.AxisLight

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology Finset

noncomputable section

def axCosHi (y : ℝ) : ℝ := axCosLo y + y ^ 6 / 479001600

def axCoshHi (y : ℝ) : ℝ := axCoshLo y + 11 * y ^ 5 / 36288000

def axShi (y : ℝ) : ℝ := (5/63) + (1/2016000) * y ^ 1 + (-667/2772000) * y ^ 2 + (41/4790016000) * y ^ 3 + (849803/2011806720000) * y ^ 4 + (-1241/894136320000) * y ^ 5 + (-489781/2897001676800000) * y ^ 6 + (2929/2715939072000000) * y ^ 7 + (-3823957/40152443240448000000) * y ^ 8 + (1583441/401524432404480000000) * y ^ 9 + (101/4957091758080000000) * y ^ 10 + (-13991/6883275984076800000000) * y ^ 11 + (575857/8094732557274316800000000) * y ^ 12 + (-12319/5828207441237508096000000) * y ^ 13 + (85747/1942735813745836032000000000) * y ^ 14 + (-12457/17484622323712524288000000000) * y ^ 15 + (3877/349692446474250485760000000000) * y ^ 16 + (-23/286112001660750397440000000000) * y ^ 17 + (1/1248488734519638097920000000000) * y ^ 18

theorem axShell_poly_hi (y : ℝ) : axShell (axCosHi y) (axCoshHi y) = y ^ 4 * axShi y := by
  unfold axShell axCosHi axCoshHi axCosLo axCoshLo axShi
  ring

theorem axCos_upper (x : ℝ) (hx : x ^ 2 ≤ 1) : Real.cos x ≤ axCosHi (x ^ 2) := by
  have hs := Real.hasSum_cos x
  have hl : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ))) atTop
      (𝓝 (Real.cos x)) := by
    have := hs.tendsto_sum_nat
    refine this.congr (fun n => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have h := (axCosTerm_antitone x hx).tendsto_le_alternating_series hl 3
  have e : ∑ i ∈ range (2 * 3 + 1), (-1 : ℝ) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ)) = axCosHi (x ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, axCosHi, axCosLo, Nat.factorial]
    push_cast
    ring
  rw [e] at h
  exact h

theorem axCosh_upper (x : ℝ) (hx : |x| ≤ 1) : Real.cosh x ≤ axCoshHi (x ^ 2) := by
  have h1 := Real.exp_bound hx (n := 10) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 10) (by norm_num)
  rw [abs_neg] at h2
  have e1 : ∑ i ∈ range 10, x ^ i / (i.factorial : ℝ) + ∑ i ∈ range 10, (-x) ^ i / (i.factorial : ℝ) = 2 * axCoshLo (x ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, axCoshLo]
    push_cast
    ring
  have e2 : |x| ^ 10 = (x ^ 2) ^ 5 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, sq_abs]
  have hK : ((Nat.succ 10 : ℕ) : ℝ) / (((Nat.factorial 10 : ℕ) : ℝ) * ((10 : ℕ) : ℝ)) = 11 / 36288000 := by
    norm_num [Nat.factorial]
  have a1 := (abs_le.1 h1).2
  have a2 := (abs_le.1 h2).2
  rw [Real.cosh_eq]
  unfold axCoshHi
  push_cast at a1 a2 hK
  rw [e2] at a1 a2
  nlinarith [a1, a2, e1, hK]

theorem axCosHi_ge (y : ℝ) (hy0 : 0 ≤ y) : axCosLo y ≤ axCosHi y := by
  unfold axCosHi
  have := pow_nonneg hy0 6
  linarith

theorem light_axis_shell_upper (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    axShell (Real.cos x) (Real.cosh x) ≤ x ^ 8 * axShi (x ^ 2) := by
  have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy1 : x ^ 2 ≤ 1 := by nlinarith
  have hc0 : 0 ≤ Real.cos x := le_trans (axCosLo_nonneg _ hy0 hy1) (axCos_lower x hy1)
  have hm := axShell_mono (Real.cos x) (axCosHi (x ^ 2)) (Real.cosh x) (axCoshHi (x ^ 2)) hc0 (axCos_upper x hy1)
    (le_of_lt (Real.cosh_pos x)) (axCosh_upper x (by rw [abs_of_nonneg hx0]; exact hx1))
  rw [axShell_poly_hi] at hm
  have e : (x ^ 2) ^ 4 = x ^ 8 := by ring
  rw [e] at hm
  exact hm

theorem axRoot_poly (κ : ℝ) :
    (3 + 2 * Real.cos (κ / 2) ^ 2) * upperRoot 0 ![κ, 0, 0] ^ 2 + 8 * Real.cos (κ / 2) * upperRoot 0 ![κ, 0, 0] +
      3 * Real.cos (κ / 2) ^ 2 - 16 = 0 := by
  obtain ⟨-, -, hf⟩ := factors_explicit 0 (by norm_num) ![κ, 0, 0]
  have h := hf (upperRoot 0 ![κ, 0, 0])
  rw [sub_self, mul_zero, light_axis_dispersion] at h
  linarith

theorem axShell_factor (κ : ℝ) :
    axShell (Real.cos (κ / 2)) (Real.cosh (κ / 2)) = (Real.cosh (κ / 2) - upperRoot 0 ![κ, 0, 0]) *
      ((3 + 2 * Real.cos (κ / 2) ^ 2) * (Real.cosh (κ / 2) + upperRoot 0 ![κ, 0, 0]) + 8 * Real.cos (κ / 2)) := by
  have h := axRoot_poly κ
  unfold axShell
  linear_combination h

theorem axUpper_eq_cosh (κ : ℝ) : upperRoot 0 ![κ, 0, 0] = Real.cosh (2 * waveRate 0 ![κ, 0, 0] / 2) := by
  obtain ⟨-, hu, -⟩ := factors_explicit 0 (by norm_num) ![κ, 0, 0]
  have hupos : 0 < upperRoot 0 ![κ, 0, 0] := by linarith
  obtain ⟨-, hcosh, -, -⟩ := rate_spec (upperRoot 0 ![κ, 0, 0]) (by rw [abs_of_pos hupos]; exact hu)
  rw [abs_of_pos hupos] at hcosh
  rw [mul_div_cancel_left₀ _ (two_ne_zero)]
  exact hcosh.symm

theorem axSinh_ratio : Tendsto (fun z : ℝ => z / Real.sinh z) (𝓝[>] 0) (𝓝 1) := by
  have hd := (Real.hasDerivAt_sinh 0)
  rw [hasDerivAt_iff_tendsto_slope] at hd
  rw [Real.cosh_zero] at hd
  have h1 : Tendsto (fun z : ℝ => Real.sinh z / z) (𝓝[>] 0) (𝓝 1) := by
    refine (hd.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [slope, Real.sinh_zero, div_eq_inv_mul]
  have h2 := h1.inv₀ one_ne_zero
  simp only [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards with z
  rw [inv_div]

theorem axis_order :
    Tendsto (fun κ : ℝ => (κ ^ 2 - (2 * waveRate 0 ![κ, 0, 0]) ^ 2) / κ ^ 8) (𝓝[>] 0) (𝓝 (5 / 36288)) := by

  have hE0 : ∀ κ : ℝ, 0 ≤ 2 * waveRate 0 ![κ, 0, 0] := by
    intro κ
    obtain ⟨-, hu, -⟩ := factors_explicit 0 (by norm_num) ![κ, 0, 0]
    have hupos : 0 < upperRoot 0 ![κ, 0, 0] := by linarith
    have := (rate_spec (upperRoot 0 ![κ, 0, 0]) (by rw [abs_of_pos hupos]; exact hu)).1
    unfold waveRate
    linarith
  have hlt : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < κ ∧ κ ≤ 2 := by
    have : Set.Ioc (0 : ℝ) 2 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [this] with κ hκ
    exact hκ
  have hκ0 : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hEt : Tendsto (fun κ : ℝ => 2 * waveRate 0 ![κ, 0, 0]) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hκ0 (Eventually.of_forall hE0) ?_
    filter_upwards [hlt] with κ hκ
    exact (light_axis_slower κ hκ.1 hκ.2).le

  have hc : Tendsto (fun κ : ℝ => Real.cos (κ / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun κ : ℝ => Real.cos (κ / 2)) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hC : Tendsto (fun κ : ℝ => Real.cosh (κ / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun κ : ℝ => Real.cosh (κ / 2)) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hE2 : Tendsto (fun κ : ℝ => 2 * waveRate 0 ![κ, 0, 0] / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hEt.div_const 2
  have hu : Tendsto (fun κ : ℝ => upperRoot 0 ![κ, 0, 0]) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_cosh.tendsto 0).comp hE2
    rw [Real.cosh_zero] at h
    refine h.congr (fun κ => ?_)
    exact (axUpper_eq_cosh κ).symm
  have hD : Tendsto (fun κ : ℝ => (3 + 2 * Real.cos (κ / 2) ^ 2) * (Real.cosh (κ / 2) + upperRoot 0 ![κ, 0, 0]) +
      8 * Real.cos (κ / 2)) (𝓝[>] 0) (𝓝 18) := by
    have := ((((hc.pow 2).const_mul 2).const_add 3).mul (hC.add hu)).add (hc.const_mul 8)
    norm_num at this
    exact this
  have hy : Tendsto (fun κ : ℝ => (κ / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun κ : ℝ => (κ / 2) ^ 2) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hS : Tendsto (fun κ : ℝ => axS ((κ / 2) ^ 2)) (𝓝[>] 0) (𝓝 (5 / 63)) := by
    have hcont : Continuous axS := by unfold axS; fun_prop
    have := (hcont.tendsto 0).comp hy
    have e : axS 0 = 5 / 63 := by unfold axS; norm_num
    rw [e] at this
    exact this
  have hShi : Tendsto (fun κ : ℝ => axShi ((κ / 2) ^ 2)) (𝓝[>] 0) (𝓝 (5 / 63)) := by
    have hcont : Continuous axShi := by unfold axShi; fun_prop
    have := (hcont.tendsto 0).comp hy
    have e : axShi 0 = 5 / 63 := by unfold axShi; norm_num
    rw [e] at this
    exact this
  have hF : Tendsto (fun κ : ℝ => axShell (Real.cos (κ / 2)) (Real.cosh (κ / 2)) / (κ / 2) ^ 8) (𝓝[>] 0) (𝓝 (5 / 63)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hS hShi ?_ ?_
    · filter_upwards [hlt] with κ hκ
      have h8 : 0 < (κ / 2) ^ 8 := by have := hκ.1; positivity
      rw [le_div_iff₀ h8]
      have := light_axis_shell_lower (κ / 2) (by linarith [hκ.1]) (by linarith [hκ.2])
      linarith
    · filter_upwards [hlt] with κ hκ
      have h8 : 0 < (κ / 2) ^ 8 := by have := hκ.1; positivity
      rw [div_le_iff₀ h8]
      have := light_axis_shell_upper (κ / 2) (by linarith [hκ.1]) (by linarith [hκ.2])
      linarith
  have hp : Tendsto (fun κ : ℝ => (κ + 2 * waveRate 0 ![κ, 0, 0]) / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hκ0.add hEt).div_const 4
      simpa using this
    · filter_upwards [hlt] with κ hκ
      have := hE0 κ
      show 0 < (κ + 2 * waveRate 0 ![κ, 0, 0]) / 4
      linarith [hκ.1]
  have hq : Tendsto (fun κ : ℝ => (κ - 2 * waveRate 0 ![κ, 0, 0]) / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hκ0.sub hEt).div_const 4
      simpa using this
    · filter_upwards [hlt] with κ hκ
      have := light_axis_slower κ hκ.1 hκ.2
      show 0 < (κ - 2 * waveRate 0 ![κ, 0, 0]) / 4
      linarith
  have hrp := axSinh_ratio.comp hp
  have hrq := axSinh_ratio.comp hq
  have hlim := ((((hF.div hD (by norm_num)).mul hrp).mul hrq).const_mul (8 / 256))
  have ev : (8 / 256 : ℝ) * (5 / 63 / 18 * 1 * 1) = 5 / 36288 := by norm_num
  rw [ev] at hlim
  refine hlim.congr' ?_
  filter_upwards [hlt] with κ hκ
  have hEk := light_axis_slower κ hκ.1 hκ.2
  have hEn := hE0 κ
  have hpp : 0 < (κ + 2 * waveRate 0 ![κ, 0, 0]) / 4 := by linarith [hκ.1]
  have hqq : 0 < (κ - 2 * waveRate 0 ![κ, 0, 0]) / 4 := by linarith
  have hsp : Real.sinh ((κ + 2 * waveRate 0 ![κ, 0, 0]) / 4) ≠ 0 := (Real.sinh_pos_iff.2 hpp).ne'
  have hsq : Real.sinh ((κ - 2 * waveRate 0 ![κ, 0, 0]) / 4) ≠ 0 := (Real.sinh_pos_iff.2 hqq).ne'
  have hc0 : 0 ≤ Real.cos (κ / 2) :=
    le_trans (axCosLo_nonneg _ (sq_nonneg _) (by nlinarith [hκ.1, hκ.2])) (axCos_lower (κ / 2) (by nlinarith [hκ.1, hκ.2]))
  have hu1 : 1 ≤ upperRoot 0 ![κ, 0, 0] := (factors_explicit 0 (by norm_num) ![κ, 0, 0]).2.1
  have hC1 : 1 ≤ Real.cosh (κ / 2) := Real.one_le_cosh _
  have hD0 : (3 + 2 * Real.cos (κ / 2) ^ 2) * (Real.cosh (κ / 2) + upperRoot 0 ![κ, 0, 0]) + 8 * Real.cos (κ / 2) ≠ 0 := by
    have : 0 < (3 + 2 * Real.cos (κ / 2) ^ 2) * (Real.cosh (κ / 2) + upperRoot 0 ![κ, 0, 0]) + 8 * Real.cos (κ / 2) := by
      positivity
    exact this.ne'
  have hcc : Real.cosh (κ / 2) - upperRoot 0 ![κ, 0, 0] =
      2 * Real.sinh ((κ + 2 * waveRate 0 ![κ, 0, 0]) / 4) * Real.sinh ((κ - 2 * waveRate 0 ![κ, 0, 0]) / 4) := by
    rw [axUpper_eq_cosh κ]
    have e1 : κ / 2 = (κ + 2 * waveRate 0 ![κ, 0, 0]) / 4 + (κ - 2 * waveRate 0 ![κ, 0, 0]) / 4 := by ring
    have e2 : 2 * waveRate 0 ![κ, 0, 0] / 2 =
        (κ + 2 * waveRate 0 ![κ, 0, 0]) / 4 - (κ - 2 * waveRate 0 ![κ, 0, 0]) / 4 := by ring
    rw [e2]
    conv_lhs => rw [e1]
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  have h8 : (κ / 2) ^ 8 ≠ 0 := by have := hκ.1; positivity
  have hk8 : κ ^ 8 ≠ 0 := by have := hκ.1; positivity
  simp only [Function.comp_apply, Pi.div_apply]
  rw [axShell_factor κ, hcc]
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
