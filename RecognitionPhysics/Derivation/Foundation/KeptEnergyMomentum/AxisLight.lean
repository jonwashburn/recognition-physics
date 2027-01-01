import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.Departure

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology Finset

noncomputable section

def axCosLo (y : ℝ) : ℝ := 1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 + y ^ 4 / 40320 - y ^ 5 / 3628800

def axCoshLo (y : ℝ) : ℝ := 1 + y / 2 + y ^ 2 / 24 + y ^ 3 / 720 + y ^ 4 / 40320

def axShell (c C : ℝ) : ℝ := (3 + 2 * c ^ 2) * C ^ 2 + 8 * c * C + 3 * c ^ 2 - 16

def axS (y : ℝ) : ℝ := (5/63) + (-1/201600) * y ^ 1 + (-29/120960) * y ^ 2 + (-1/43545600) * y ^ 3 + (3947/12192768000) * y ^ 4 + (173/24385536000) * y ^ 5 + (-407/2633637888000) * y ^ 6 + (-1/73156608000) * y ^ 7 + (211/553063956480000) * y ^ 8 + (-737/66367674777600000) * y ^ 9 + (1/3687093043200000) * y ^ 10 + (-17/1592824194662400000) * y ^ 11 + (1129/2675944647032832000000) * y ^ 12 + (-17/2675944647032832000000) * y ^ 13 + (1/10703778588131328000000) * y ^ 14

theorem axShell_poly (y : ℝ) : axShell (axCosLo y) (axCoshLo y) = y ^ 4 * axS y := by
  unfold axShell axCosLo axCoshLo axS
  ring

theorem axS_pos (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 < axS y := by
  have p1 := pow_le_one₀ (n := 1) hy0 hy1
  have q1 : 0 ≤ y ^ 1 := pow_nonneg hy0 1
  have p2 := pow_le_one₀ (n := 2) hy0 hy1
  have q2 : 0 ≤ y ^ 2 := pow_nonneg hy0 2
  have p3 := pow_le_one₀ (n := 3) hy0 hy1
  have q3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have p4 := pow_le_one₀ (n := 4) hy0 hy1
  have q4 : 0 ≤ y ^ 4 := pow_nonneg hy0 4
  have p5 := pow_le_one₀ (n := 5) hy0 hy1
  have q5 : 0 ≤ y ^ 5 := pow_nonneg hy0 5
  have p6 := pow_le_one₀ (n := 6) hy0 hy1
  have q6 : 0 ≤ y ^ 6 := pow_nonneg hy0 6
  have p7 := pow_le_one₀ (n := 7) hy0 hy1
  have q7 : 0 ≤ y ^ 7 := pow_nonneg hy0 7
  have p8 := pow_le_one₀ (n := 8) hy0 hy1
  have q8 : 0 ≤ y ^ 8 := pow_nonneg hy0 8
  have p9 := pow_le_one₀ (n := 9) hy0 hy1
  have q9 : 0 ≤ y ^ 9 := pow_nonneg hy0 9
  have p10 := pow_le_one₀ (n := 10) hy0 hy1
  have q10 : 0 ≤ y ^ 10 := pow_nonneg hy0 10
  have p11 := pow_le_one₀ (n := 11) hy0 hy1
  have q11 : 0 ≤ y ^ 11 := pow_nonneg hy0 11
  have p12 := pow_le_one₀ (n := 12) hy0 hy1
  have q12 : 0 ≤ y ^ 12 := pow_nonneg hy0 12
  have p13 := pow_le_one₀ (n := 13) hy0 hy1
  have q13 : 0 ≤ y ^ 13 := pow_nonneg hy0 13
  have p14 := pow_le_one₀ (n := 14) hy0 hy1
  have q14 : 0 ≤ y ^ 14 := pow_nonneg hy0 14
  unfold axS
  linarith

theorem axCosTerm_antitone (x : ℝ) (hx : x ^ 2 ≤ 1) :
    Antitone (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have hf : ((2 * (n + 1)).factorial : ℝ) = ((2 * n + 2) * (2 * n + 1) : ℝ) * ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hp : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by rw [← pow_add]; ring_nf
  rw [hf, hp]
  have h0 : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
  have hF : 0 < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hk : (1 : ℝ) ≤ (2 * n + 2) * (2 * n + 1) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_le_div_iff₀ (by positivity) hF]
  have : x ^ (2 * n) * x ^ 2 * ((2 * n).factorial : ℝ) ≤ x ^ (2 * n) * ((2 * n + 2) * (2 * n + 1) * ((2 * n).factorial : ℝ)) := by
    have h1 : x ^ 2 * ((2 * n).factorial : ℝ) ≤ (2 * n + 2) * (2 * n + 1) * ((2 * n).factorial : ℝ) := by
      nlinarith
    nlinarith
  linarith

theorem axCos_lower (x : ℝ) (hx : x ^ 2 ≤ 1) : axCosLo (x ^ 2) ≤ Real.cos x := by
  have hs := Real.hasSum_cos x
  have hl : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ))) atTop
      (𝓝 (Real.cos x)) := by
    have := hs.tendsto_sum_nat
    refine this.congr (fun n => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have h := (axCosTerm_antitone x hx).alternating_series_le_tendsto hl 3
  have e : ∑ i ∈ range (2 * 3), (-1 : ℝ) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ)) = axCosLo (x ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, axCosLo, Nat.factorial]
    push_cast
    ring
  rw [e] at h
  exact h

theorem axCosh_lower (x : ℝ) : axCoshLo (x ^ 2) ≤ Real.cosh x := by
  have hs := Real.hasSum_cosh x
  have h := sum_le_hasSum (range 5) (fun i _ => by
    have : 0 ≤ x ^ (2 * i) := by rw [pow_mul]; positivity
    positivity) hs
  have e : ∑ i ∈ range 5, x ^ (2 * i) / ((2 * i).factorial : ℝ) = axCoshLo (x ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, axCoshLo, Nat.factorial]
    push_cast
    ring
  rw [e] at h
  exact h

theorem axCosLo_nonneg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ axCosLo y := by
  unfold axCosLo
  have h2 := pow_le_one₀ (n := 2) hy0 hy1
  have h3 := pow_le_one₀ (n := 3) hy0 hy1
  have h4 := pow_nonneg hy0 4
  have h5 := pow_le_one₀ (n := 5) hy0 hy1
  have g2 := pow_nonneg hy0 2
  have g3 := pow_nonneg hy0 3
  linarith

theorem axCoshLo_ge_one (y : ℝ) (hy0 : 0 ≤ y) : 1 ≤ axCoshLo y := by
  unfold axCoshLo
  have := pow_nonneg hy0 2
  have := pow_nonneg hy0 3
  have := pow_nonneg hy0 4
  linarith

theorem axShell_mono (c c' C C' : ℝ) (hc : 0 ≤ c) (hcc : c ≤ c') (hC : 0 ≤ C) (hCC : C ≤ C') :
    axShell c C ≤ axShell c' C' := by
  unfold axShell
  have h1 : c * C ≤ c' * C' := mul_le_mul hcc hCC hC (le_trans hc hcc)
  have h2 : 0 ≤ c * C := mul_nonneg hc hC
  have h3 : c ^ 2 ≤ c' ^ 2 := by nlinarith
  have h4 : C ^ 2 ≤ C' ^ 2 := by nlinarith
  have h5 : (c * C) ^ 2 ≤ (c' * C') ^ 2 := by nlinarith
  nlinarith

theorem light_axis_shell_lower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 8 * axS (x ^ 2) ≤ axShell (Real.cos x) (Real.cosh x) := by
  have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy1 : x ^ 2 ≤ 1 := by nlinarith
  have hm := axShell_mono (axCosLo (x ^ 2)) (Real.cos x) (axCoshLo (x ^ 2)) (Real.cosh x) (axCosLo_nonneg _ hy0 hy1) (axCos_lower x hy1)
    (by linarith [axCoshLo_ge_one _ hy0]) (axCosh_lower x)
  rw [axShell_poly] at hm
  have e : (x ^ 2) ^ 4 = x ^ 8 := by ring
  rw [e] at hm
  exact hm

theorem light_axis_slower (κ : ℝ) (h0 : 0 < κ) (h2 : κ ≤ 2) : 2 * waveRate 0 ![κ, 0, 0] < κ := by
  rw [slower_iff 0 (by norm_num) _ κ h0.le, light_axis_dispersion]
  have hx0 : 0 ≤ κ / 2 := by linarith
  have hx1 : κ / 2 ≤ 1 := by linarith
  have hlow := light_axis_shell_lower (κ / 2) hx0 hx1
  have hS := axS_pos ((κ / 2) ^ 2) (sq_nonneg _) (by nlinarith)
  have hx8 : 0 < (κ / 2) ^ 8 := by positivity
  have hpos : 0 < axShell (Real.cos (κ / 2)) (Real.cosh (κ / 2)) := lt_of_lt_of_le (mul_pos hx8 hS) hlow
  unfold axShell at hpos
  linarith

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
