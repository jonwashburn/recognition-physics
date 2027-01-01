import Mathlib

namespace RecognitionPhysics
namespace Cosmology
namespace EntropyPerPhoton

open Filter Topology

def gPhoton : ℚ := 2

def gElectron : ℚ := 4

def gNeutrino : ℚ := 6

def fermionWeight : ℚ := 7 / 8

def gBefore : ℚ := gPhoton + fermionWeight * gElectron

def gAfter : ℚ := gPhoton

def dilutionCubed : ℚ := gAfter / gBefore

theorem dilutionCubed_eq : dilutionCubed = 4 / 11 := by
  unfold dilutionCubed gAfter gBefore gPhoton fermionWeight gElectron
  norm_num

def gStarS : ℚ := gPhoton + fermionWeight * gNeutrino * dilutionCubed

theorem gStarS_eq : gStarS = 43 / 11 := by
  unfold gStarS gPhoton fermionWeight gNeutrino
  rw [dilutionCubed_eq]
  norm_num

noncomputable def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

lemma zeta3_summable : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
  have h := (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
  have h1 := ((summable_nat_add_iff 1).mpr h)
  refine h1.congr fun n => ?_
  push_cast
  ring_nf

lemma tail_summable : Summable (fun n : ℕ => 1 / ((n : ℝ) + 41) ^ 3) := by
  have h := (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
  have h41 := ((summable_nat_add_iff 41).mpr h)
  refine h41.congr fun n => ?_
  push_cast
  ring_nf

lemma zeta3_split :
    zeta3 = (∑ i ∈ Finset.range 40, 1 / ((i : ℝ) + 1) ^ 3)
      + ∑' n : ℕ, 1 / ((n : ℝ) + 41) ^ 3 := by
  have h := zeta3_summable.sum_add_tsum_nat_add 40
  unfold zeta3
  rw [← h]
  congr 1
  refine tsum_congr fun n => ?_
  push_cast
  ring_nf

noncomputable def gLo (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 41) * ((n : ℝ) + 42))

lemma gLo_nonneg (n : ℕ) : 0 ≤ gLo n := by unfold gLo; positivity

lemma gLo_tendsto : Tendsto gLo atTop (𝓝 0) := by
  apply squeeze_zero gLo_nonneg (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  unfold gLo
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma gLo_step (n : ℕ) :
    gLo n - gLo (n + 1) = 1 / (((n : ℝ) + 41) * ((n : ℝ) + 42) * ((n : ℝ) + 43)) := by
  unfold gLo
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast
  field_simp
  ring

lemma gLo_antitone (n : ℕ) : 0 ≤ gLo n - gLo (n + 1) := by
  rw [gLo_step]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  positivity

lemma hasSum_gLo : HasSum (fun n : ℕ => gLo n - gLo (n + 1)) (gLo 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg gLo_antitone]
  have hps : ∀ n : ℕ, ∑ i ∈ Finset.range n, (gLo i - gLo (i + 1)) = gLo 0 - gLo n :=
    fun n => Finset.sum_range_sub' gLo n
  simp only [hps]
  simpa using tendsto_const_nhds.sub gLo_tendsto

lemma term_lo (n : ℕ) : gLo n - gLo (n + 1) ≤ 1 / ((n : ℝ) + 41) ^ 3 := by
  rw [gLo_step]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma tail_ge : (1 : ℝ) / 3444 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 41) ^ 3 := by
  have h0 : gLo 0 = 1 / 3444 := by unfold gLo; norm_num
  exact h0 ▸ hasSum_le term_lo hasSum_gLo tail_summable.hasSum

noncomputable def gHi (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 40) * ((n : ℝ) + 41))

lemma gHi_tendsto : Tendsto gHi atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by unfold gHi; positivity) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold gHi
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma gHi_step (n : ℕ) :
    gHi n - gHi (n + 1) = 1 / (((n : ℝ) + 40) * ((n : ℝ) + 41) * ((n : ℝ) + 42)) := by
  unfold gHi
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast
  field_simp
  ring

lemma gHi_antitone (n : ℕ) : 0 ≤ gHi n - gHi (n + 1) := by
  rw [gHi_step]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  positivity

lemma hasSum_gHi : HasSum (fun n : ℕ => gHi n - gHi (n + 1)) (gHi 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg gHi_antitone]
  have hps : ∀ n : ℕ, ∑ i ∈ Finset.range n, (gHi i - gHi (i + 1)) = gHi 0 - gHi n :=
    fun n => Finset.sum_range_sub' gHi n
  simp only [hps]
  simpa using tendsto_const_nhds.sub gHi_tendsto

lemma term_hi (n : ℕ) : 1 / ((n : ℝ) + 41) ^ 3 ≤ gHi n - gHi (n + 1) := by
  rw [gHi_step]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma tail_le : (∑' n : ℕ, 1 / ((n : ℝ) + 41) ^ 3) ≤ 1 / 3280 := by
  have h0 : gHi 0 = 1 / 3280 := by unfold gHi; norm_num
  exact h0 ▸ hasSum_le term_hi tail_summable.hasSum hasSum_gHi

lemma S40_gt :
    (1.2017520 : ℝ) < ∑ i ∈ Finset.range 40, 1 / ((i : ℝ) + 1) ^ 3 := by
  norm_num [Finset.sum_range_succ]

lemma S40_lt :
    (∑ i ∈ Finset.range 40, 1 / ((i : ℝ) + 1) ^ 3) < 1.2017522 := by
  norm_num [Finset.sum_range_succ]

theorem zeta3_gt : (1.202042 : ℝ) < zeta3 := by
  rw [zeta3_split]
  have h1 := S40_gt
  have h2 := tail_ge
  linarith

theorem zeta3_lt : zeta3 < (1.202065 : ℝ) := by
  rw [zeta3_split]
  have h1 := S40_lt
  have h2 := tail_le
  linarith

theorem zeta3_pos : 0 < zeta3 := lt_trans (by norm_num) zeta3_gt

theorem pi4_gt : (97.40900 : ℝ) < Real.pi ^ 4 := by
  have h := Real.pi_gt_d6
  calc (97.40900 : ℝ) < (3.141592 : ℝ) ^ 4 := by norm_num
    _ < Real.pi ^ 4 := by
        apply pow_lt_pow_left₀ h (by norm_num)
        norm_num

theorem pi4_lt : Real.pi ^ 4 < (97.40914 : ℝ) := by
  have h := Real.pi_lt_d6
  calc Real.pi ^ 4 < (3.141593 : ℝ) ^ 4 := by
        apply pow_lt_pow_left₀ h (le_of_lt Real.pi_pos)
        norm_num
    _ < (97.40914 : ℝ) := by norm_num

noncomputable def entropyPerPhoton : ℝ := Real.pi ^ 4 * (43 / 11) / (45 * zeta3)

theorem entropyPerPhoton_eq_formula :
    entropyPerPhoton = Real.pi ^ 4 * (gStarS : ℝ) / (45 * zeta3) := by
  rw [gStarS_eq]
  norm_num [entropyPerPhoton]

theorem entropyPerPhoton_eq_ratio (T : ℝ) (hT : T ≠ 0) :
    (2 * Real.pi ^ 2 / 45 * (gStarS : ℝ) * T ^ 3)
      / (2 * zeta3 / Real.pi ^ 2 * T ^ 3) = entropyPerPhoton := by
  rw [entropyPerPhoton_eq_formula]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hz : zeta3 ≠ 0 := ne_of_gt zeta3_pos
  field_simp

theorem entropyPerPhoton_gt : (7.0393 : ℝ) < entropyPerPhoton := by
  have hz := zeta3_lt
  have hp := pi4_gt
  have hzpos := zeta3_pos
  unfold entropyPerPhoton
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 45 * zeta3)]
  nlinarith

theorem entropyPerPhoton_lt : entropyPerPhoton < (7.0396 : ℝ) := by
  have hz := zeta3_gt
  have hp := pi4_lt
  have hzpos := zeta3_pos
  unfold entropyPerPhoton
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 45 * zeta3)]
  nlinarith

theorem entropyPerPhoton_pos : 0 < entropyPerPhoton :=
  lt_trans (by norm_num) entropyPerPhoton_gt

theorem entropyPerPhoton_near_704 : |entropyPerPhoton - 7.04| < 0.0007 := by
  rw [abs_sub_lt_iff]
  constructor
  · linarith [entropyPerPhoton_lt]
  · linarith [entropyPerPhoton_gt]

end EntropyPerPhoton
end Cosmology
end RecognitionPhysics
