import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResidualTarget
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammar

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace SeamGrammarVerdict

open SeamGrammar
open Constants.ExternalAnchors

noncomputable section

theorem log_rho_eq :
    Real.log ResponseWeights.rho = -Real.log Constants.phi := by
  unfold ResponseWeights.rho
  rw [one_div, Real.log_inv]

theorem corrected_eq_exp (d : ℝ) :
    correctedAlphaInv d =
      channelBudget *
        Real.exp (-(Real.log Constants.phi * (spectralLoad + d))) := by
  rfl

theorem log_phi_gt : (0.4812118 : ℝ) < Real.log Constants.phi := by
  rw [Real.lt_log_iff_exp_lt Constants.phi_pos]
  have habs : |(0.4812118 : ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound habs (n := 9) (by norm_num)
  have hS : (∑ m ∈ Finset.range 9, (0.4812118 : ℝ) ^ m / (m.factorial : ℝ)) =
      1 + 0.4812118 + 0.4812118 ^ 2 / 2 + 0.4812118 ^ 3 / 6 +
        0.4812118 ^ 4 / 24 + 0.4812118 ^ 5 / 120 + 0.4812118 ^ 6 / 720 +
        0.4812118 ^ 7 / 5040 + 0.4812118 ^ 8 / 40320 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hcoef : (((9 : ℕ).succ : ℝ) / (((9 : ℕ).factorial : ℝ) * (9 : ℕ))) =
      10 / 3265920 := by
    norm_num [Nat.factorial]
  rw [hS, hcoef, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.4812118)] at hb
  have h2 := (abs_le.mp hb).2
  have hnum : (1 + 0.4812118 + 0.4812118 ^ 2 / 2 + 0.4812118 ^ 3 / 6 +
      0.4812118 ^ 4 / 24 + 0.4812118 ^ 5 / 120 + 0.4812118 ^ 6 / 720 +
      0.4812118 ^ 7 / 5040 + 0.4812118 ^ 8 / 40320 +
      0.4812118 ^ 9 * (10 / 3265920) : ℝ) < 1.6180339885 := by norm_num
  have hphi := SeamGrammar.phi_gt
  linarith

theorem log_phi_lt : Real.log Constants.phi < (0.48121183 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp Constants.phi_pos]
  have hlb := Real.sum_le_exp_of_nonneg
    (x := (0.48121183 : ℝ)) (by norm_num) 10
  have hS : (∑ m ∈ Finset.range 10, (0.48121183 : ℝ) ^ m / (m.factorial : ℝ)) =
      1 + 0.48121183 + 0.48121183 ^ 2 / 2 + 0.48121183 ^ 3 / 6 +
        0.48121183 ^ 4 / 24 + 0.48121183 ^ 5 / 120 + 0.48121183 ^ 6 / 720 +
        0.48121183 ^ 7 / 5040 + 0.48121183 ^ 8 / 40320 +
        0.48121183 ^ 9 / 362880 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [hS] at hlb
  have hnum : (1.618033989 : ℝ) <
      1 + 0.48121183 + 0.48121183 ^ 2 / 2 + 0.48121183 ^ 3 / 6 +
        0.48121183 ^ 4 / 24 + 0.48121183 ^ 5 / 120 + 0.48121183 ^ 6 / 720 +
        0.48121183 ^ 7 / 5040 + 0.48121183 ^ 8 / 40320 +
        0.48121183 ^ 9 / 362880 := by norm_num
  have hphi := SeamGrammar.phi_lt
  linarith

theorem log_phi_pos : (0 : ℝ) < Real.log Constants.phi :=
  lt_trans (by norm_num) log_phi_gt

private theorem sum5_eq (c : ℝ) :
    (∑ m ∈ Finset.range 5, (-c) ^ m / (m.factorial : ℝ)) =
      1 - c + c ^ 2 / 2 - c ^ 3 / 6 + c ^ 4 / 24 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

private theorem exp_neg_window {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 - c + c ^ 2 / 2 - c ^ 3 / 6 + c ^ 4 / 24 - c ^ 5 / 100 ≤
        Real.exp (-c) ∧
      Real.exp (-c) ≤
        1 - c + c ^ 2 / 2 - c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 100 := by
  have habs : |(-c : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hc0]; exact hc1
  have hb := Real.exp_bound habs (n := 5) (by norm_num)
  have hcoef : (((5 : ℕ).succ : ℝ) / (((5 : ℕ).factorial : ℝ) * (5 : ℕ))) =
      1 / 100 := by
    norm_num [Nat.factorial]
  rw [sum5_eq c, hcoef, abs_neg, abs_of_nonneg hc0] at hb
  have h := abs_le.mp hb
  constructor
  · have := h.1
    nlinarith [this]
  · have := h.2
    nlinarith [this]

theorem corrected_delta2_lt :
    correctedAlphaInv delta2grammar < (137.0359948 : ℝ) := by
  rw [corrected_eq_exp]
  set E : ℝ :=
    Real.exp (-(Real.log Constants.phi * (spectralLoad + delta2grammar)))
    with hE_def

  have hA_gt : (0.0180292619 : ℝ) < spectralLoad + delta2grammar := by
    have h1 := spectralLoad_gt
    have h2 := delta2grammar_gt
    linarith
  have hprod : (0.4812118 * 0.0180292619 : ℝ) <
      Real.log Constants.phi * (spectralLoad + delta2grammar) :=
    mul_lt_mul'' log_phi_gt hA_gt (by norm_num) (by norm_num)
  have hexp_lt : E < Real.exp (-(0.4812118 * 0.0180292619 : ℝ)) := by
    rw [hE_def]
    exact Real.exp_lt_exp.2 (by linarith)
  have hpoint := (exp_neg_window
    (c := (0.4812118 * 0.0180292619 : ℝ)) (by norm_num) (by norm_num)).2
  have hnum : (1 - (0.4812118 * 0.0180292619) +
      (0.4812118 * 0.0180292619) ^ 2 / 2 - (0.4812118 * 0.0180292619) ^ 3 / 6 +
      (0.4812118 * 0.0180292619) ^ 4 / 24 +
      (0.4812118 * 0.0180292619) ^ 5 / 100 : ℝ) < 0.9913616334 := by norm_num
  have hE_lt : E < (0.9913616334 : ℝ) := by linarith
  have hE_pos : (0 : ℝ) < E := Real.exp_pos _
  have step1 : channelBudget * E < (138.2300767580 : ℝ) * E :=
    mul_lt_mul_of_pos_right channelBudget_lt hE_pos
  have step2 : (138.2300767580 : ℝ) * E <
      (138.2300767580 : ℝ) * 0.9913616334 :=
    mul_lt_mul_of_pos_left hE_lt (by norm_num)
  have step3 : ((138.2300767580 : ℝ) * 0.9913616334 : ℝ) < 137.0359948 := by
    norm_num
  linarith

theorem corrected_delta2_gt :
    (137.0359944 : ℝ) < correctedAlphaInv delta2grammar := by
  rw [corrected_eq_exp]
  set E : ℝ :=
    Real.exp (-(Real.log Constants.phi * (spectralLoad + delta2grammar)))
    with hE_def

  have hA_lt : spectralLoad + delta2grammar < (0.0180292631 : ℝ) := by
    have h1 := spectralLoad_lt
    have h2 := delta2grammar_lt
    linarith
  have hA_nn : (0 : ℝ) ≤ spectralLoad + delta2grammar := by
    have h1 := spectralLoad_pos
    have h2 := delta2grammar_gt
    linarith
  have hprod : Real.log Constants.phi * (spectralLoad + delta2grammar) <
      (0.48121183 * 0.0180292631 : ℝ) :=
    mul_lt_mul'' log_phi_lt hA_lt log_phi_pos.le hA_nn
  have hexp_gt : Real.exp (-(0.48121183 * 0.0180292631 : ℝ)) < E := by
    rw [hE_def]
    exact Real.exp_lt_exp.2 (by linarith)
  have hpoint := (exp_neg_window
    (c := (0.48121183 * 0.0180292631 : ℝ)) (by norm_num) (by norm_num)).1
  have hnum : (0.9913616322 : ℝ) <
      1 - (0.48121183 * 0.0180292631) + (0.48121183 * 0.0180292631) ^ 2 / 2 -
        (0.48121183 * 0.0180292631) ^ 3 / 6 +
        (0.48121183 * 0.0180292631) ^ 4 / 24 -
        (0.48121183 * 0.0180292631) ^ 5 / 100 := by norm_num
  have hE_gt : (0.9913616322 : ℝ) < E := by linarith
  have step1 : (137.0359944 : ℝ) < 138.2300767579 * 0.9913616322 := by
    norm_num
  have step2 : (138.2300767579 : ℝ) * 0.9913616322 <
      (138.2300767579 : ℝ) * E :=
    mul_lt_mul_of_pos_left hE_gt (by norm_num)
  have step3 : (138.2300767579 : ℝ) * E < channelBudget * E :=
    mul_lt_mul_of_pos_right channelBudget_gt (Real.exp_pos _)
  linarith

theorem miss_band :
    (0.0000043 : ℝ) < alpha_inv_CODATA - correctedAlphaInv delta2grammar ∧
      alpha_inv_CODATA - correctedAlphaInv delta2grammar < (0.0000048 : ℝ) := by
  have hC : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
  have h1 := corrected_delta2_lt
  have h2 := corrected_delta2_gt
  constructor
  · rw [hC]; linarith
  · rw [hC]; linarith

theorem miss_exceeds_codata_window :
    alpha_inv_CODATA_uncertainty <
      alpha_inv_CODATA - correctedAlphaInv delta2grammar := by
  have hu : alpha_inv_CODATA_uncertainty = (0.000000021 : ℝ) := rfl
  have h := miss_band.1
  rw [hu]; linarith

private theorem channelBudget_pos_kernel : (0 : ℝ) < channelBudget := by
  rw [channelBudget_eq]
  positivity

theorem corrected_strictAnti {a b : ℝ} (hab : a < b) :
    correctedAlphaInv b < correctedAlphaInv a := by
  unfold correctedAlphaInv
  simp only [ResponseWeights.contWeight_eq_rpow]
  refine mul_lt_mul_of_pos_left ?_ channelBudget_pos_kernel
  exact Real.rpow_lt_rpow_of_exponent_gt ResponseWeights.rho_pos
    ResponseWeights.rho_lt_one (by linarith)

theorem seamGrammar_misses : ¬ SeamDerivationCloses delta2grammar := by
  intro h
  unfold SeamDerivationCloses at h
  have h1 := corrected_delta2_lt
  rw [h] at h1
  have hC : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
  rw [hC] at h1
  norm_num at h1

theorem closingLoad_lt_delta2grammar : closingLoad < delta2grammar := by
  by_contra hcon
  push_neg at hcon
  have hle : correctedAlphaInv closingLoad ≤
      correctedAlphaInv delta2grammar := by
    rcases eq_or_lt_of_le hcon with heq | hlt
    · rw [heq]
    · exact (corrected_strictAnti hlt).le
  rw [corrected_at_closingLoad] at hle
  have hC : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
  rw [hC] at hle
  have h1 := corrected_delta2_lt
  linarith

theorem corrected_eleven_gt :
    alpha_inv_CODATA < correctedAlphaInv (11 * seamExcess) := by
  rw [corrected_eq_exp]
  set E : ℝ :=
    Real.exp (-(Real.log Constants.phi * (spectralLoad + 11 * seamExcess)))
    with hE_def
  have hB_lt : spectralLoad + 11 * seamExcess < (0.01802828817 : ℝ) := by
    have h1 := spectralLoad_lt
    have h2 := seamExcess_lt
    linarith
  have hB_nn : (0 : ℝ) ≤ spectralLoad + 11 * seamExcess := by
    have h1 := spectralLoad_pos
    have h2 := seamExcess_pos
    linarith
  have hprod : Real.log Constants.phi * (spectralLoad + 11 * seamExcess) <
      (0.48121183 * 0.01802828817 : ℝ) :=
    mul_lt_mul'' log_phi_lt hB_lt log_phi_pos.le hB_nn
  have hexp_gt : Real.exp (-(0.48121183 * 0.01802828817 : ℝ)) < E := by
    rw [hE_def]
    exact Real.exp_lt_exp.2 (by linarith)
  have hpoint := (exp_neg_window
    (c := (0.48121183 * 0.01802828817 : ℝ)) (by norm_num) (by norm_num)).1
  have hnum : (0.9913620973 : ℝ) <
      1 - (0.48121183 * 0.01802828817) +
        (0.48121183 * 0.01802828817) ^ 2 / 2 -
        (0.48121183 * 0.01802828817) ^ 3 / 6 +
        (0.48121183 * 0.01802828817) ^ 4 / 24 -
        (0.48121183 * 0.01802828817) ^ 5 / 100 := by norm_num
  have hE_gt : (0.9913620973 : ℝ) < E := by linarith
  have hC : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
  have step1 : (137.035999177 : ℝ) < 138.2300767579 * 0.9913620973 := by
    norm_num
  have step2 : (138.2300767579 : ℝ) * 0.9913620973 <
      (138.2300767579 : ℝ) * E :=
    mul_lt_mul_of_pos_left hE_gt (by norm_num)
  have step3 : (138.2300767579 : ℝ) * E < channelBudget * E :=
    mul_lt_mul_of_pos_right channelBudget_gt (Real.exp_pos _)
  rw [hC]
  linarith

theorem eleven_lt_closingLoad : 11 * seamExcess < closingLoad := by
  by_contra hcon
  push_neg at hcon
  have hle : correctedAlphaInv (11 * seamExcess) ≤
      correctedAlphaInv closingLoad := by
    rcases eq_or_lt_of_le hcon with heq | hlt
    · rw [heq]
    · exact (corrected_strictAnti hlt).le
  rw [corrected_at_closingLoad] at hle
  have h1 := corrected_eleven_gt
  linarith

theorem closingLoad_between :
    11 * seamExcess < closingLoad ∧ closingLoad < 12 * seamExcess := by
  refine ⟨eleven_lt_closingLoad, ?_⟩
  have h := closingLoad_lt_delta2grammar
  rw [delta2grammar_eq] at h
  exact h

theorem no_integer_seam_count_closes (n : ℕ) :
    ¬ SeamDerivationCloses ((n : ℝ) * seamExcess) := by
  intro h
  rw [seam_closes_iff] at h
  have hu := seamExcess_pos
  have hbr := closingLoad_between
  rcases le_or_gt n 11 with hn | hn
  · have hcast : (n : ℝ) ≤ 11 := by exact_mod_cast hn
    have hle : (n : ℝ) * seamExcess ≤ 11 * seamExcess :=
      mul_le_mul_of_nonneg_right hcast hu.le
    rw [h] at hle
    linarith [hbr.1]
  · have h12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hge : 12 * seamExcess ≤ (n : ℝ) * seamExcess :=
      mul_le_mul_of_nonneg_right h12 hu.le
    rw [h] at hge
    linarith [hbr.2]

theorem no_signed_integer_seam_count_closes (n : ℤ) :
    ¬ SeamDerivationCloses ((n : ℝ) * seamExcess) := by
  rw [seam_closes_iff]
  have h := closingLoad_between
  rcases le_or_gt n 11 with hn | hn
  · have hc : (n : ℝ) ≤ 11 := by exact_mod_cast hn
    exact ne_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc seamExcess_pos.le) h.1)
  · have hint : (12 : ℤ) ≤ n := by omega
    have hc : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hint
    exact ne_of_gt (lt_of_lt_of_le h.2 (mul_le_mul_of_nonneg_right hc seamExcess_pos.le))

def o2Prediction : ℝ := delta3grammar

def o2AlphaShift : ℝ :=
  correctedAlphaInv (2 * spectralLoad ^ 3) - correctedAlphaInv delta2grammar

theorem o2AlphaShift_eq :
    o2AlphaShift =
      channelBudget *
        ResponseWeights.rho ^ (spectralLoad + 2 * spectralLoad ^ 3) *
        (1 - Real.exp (-(Real.log Constants.phi * delta3grammar))) := by
  unfold o2AlphaShift correctedAlphaInv
  simp only [ResponseWeights.contWeight_eq_rpow]
  have hsplit : ResponseWeights.rho ^ (spectralLoad + delta2grammar) =
      ResponseWeights.rho ^ (spectralLoad + 2 * spectralLoad ^ 3) *
        ResponseWeights.rho ^ (delta3grammar : ℝ) := by
    rw [← Real.rpow_add ResponseWeights.rho_pos]
    congr 1
    unfold delta3grammar
    ring
  have htail : ResponseWeights.rho ^ (delta3grammar : ℝ) =
      Real.exp (-(Real.log Constants.phi * delta3grammar)) := by
    rw [Real.rpow_def_of_pos ResponseWeights.rho_pos, log_rho_eq,
      neg_mul]
  rw [hsplit, htail]
  ring

theorem eps_band :
    (0.0000000000913 : ℝ) < Real.log Constants.phi * delta3grammar ∧
      Real.log Constants.phi * delta3grammar < (0.0000000000914 : ℝ) := by
  constructor
  · have hprod : (0.4812118 * 0.00000000018987 : ℝ) <
        Real.log Constants.phi * delta3grammar :=
      mul_lt_mul'' log_phi_gt delta3grammar_gt (by norm_num) (by norm_num)
    have : (0.0000000000913 : ℝ) < 0.4812118 * 0.00000000018987 := by norm_num
    linarith
  · have hprod : Real.log Constants.phi * delta3grammar <
        (0.48121183 * 0.00000000018989 : ℝ) :=
      mul_lt_mul'' log_phi_lt delta3grammar_lt log_phi_pos.le
        delta3grammar_pos.le
    have : (0.48121183 * 0.00000000018989 : ℝ) < 0.0000000000914 := by
      norm_num
    linarith

theorem o2AlphaShift_lt : o2AlphaShift < (0.0000000127 : ℝ) := by
  rw [o2AlphaShift_eq]
  set ε : ℝ := Real.log Constants.phi * delta3grammar with hε_def
  set R : ℝ := ResponseWeights.rho ^
    (spectralLoad + 2 * spectralLoad ^ 3) with hR_def
  have hε_pos : (0 : ℝ) < ε :=
    mul_pos log_phi_pos delta3grammar_pos
  have hε_hi : ε < (0.0000000000914 : ℝ) := eps_band.2
  have hfac_le : 1 - Real.exp (-ε) ≤ ε := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have hR_lt : R < 1 := by
    rw [hR_def]
    apply Real.rpow_lt_one ResponseWeights.rho_nonneg
      ResponseWeights.rho_lt_one
    have h1 := spectralLoad_pos
    have h3 : 0 < spectralLoad ^ 3 := pow_pos h1 3
    linarith
  have hR_pos : 0 < R := by
    rw [hR_def]
    exact Real.rpow_pos_of_pos ResponseWeights.rho_pos _
  have hS0 := channelBudget_pos
  have hSR_pos : 0 < channelBudget * R := mul_pos hS0 hR_pos
  have step1 : channelBudget * R * (1 - Real.exp (-ε)) ≤
      channelBudget * R * ε :=
    mul_le_mul_of_nonneg_left hfac_le hSR_pos.le
  have step2 : channelBudget * R * ε < channelBudget * ε := by
    have h := mul_lt_mul_of_pos_left hR_lt hS0
    rw [mul_one] at h
    exact mul_lt_mul_of_pos_right h hε_pos
  have step3 : channelBudget * ε <
      (138.2300767580 : ℝ) * 0.0000000000914 :=
    mul_lt_mul'' channelBudget_lt hε_hi hS0.le hε_pos.le
  have step4 : ((138.2300767580 : ℝ) * 0.0000000000914 : ℝ) <
      0.0000000127 := by norm_num
  linarith

theorem o2AlphaShift_gt : (0.0000000125 : ℝ) < o2AlphaShift := by
  set ε : ℝ := Real.log Constants.phi * delta3grammar with hε_def
  have hε_lo : (0.0000000000913 : ℝ) < ε := eps_band.1
  have hε_hi : ε < (0.0000000000914 : ℝ) := eps_band.2
  have hε_pos : (0 : ℝ) < ε := lt_trans (by norm_num) hε_lo

  have hgeom : Real.exp (-ε) * Real.exp ε = 1 := by
    have harg : (-ε + ε : ℝ) = 0 := by ring
    rw [← Real.exp_add, harg, Real.exp_zero]
  have h1e : ε + 1 ≤ Real.exp ε := Real.add_one_le_exp ε
  have hEpos : (0 : ℝ) < Real.exp (-ε) := Real.exp_pos _
  have hfac_ge : ε * (1 - ε) ≤ 1 - Real.exp (-ε) := by
    have hstep : Real.exp (-ε) * (ε + 1) ≤ 1 := by
      calc Real.exp (-ε) * (ε + 1) ≤ Real.exp (-ε) * Real.exp ε :=
            mul_le_mul_of_nonneg_left h1e hEpos.le
        _ = 1 := hgeom
    have hlow : 1 - ε ≤ Real.exp (-ε) := by
      have h := Real.add_one_le_exp (-ε)
      linarith
    nlinarith [hstep, hlow, hε_pos]

  have hkey : correctedAlphaInv delta2grammar * (1 - Real.exp (-ε)) ≤
      o2AlphaShift := by
    rw [o2AlphaShift_eq, corrected_eq_exp]
    have hmono : ResponseWeights.rho ^
        (spectralLoad + delta2grammar) ≤
          ResponseWeights.rho ^
            (spectralLoad + 2 * spectralLoad ^ 3) := by
      apply Real.rpow_le_rpow_of_exponent_ge ResponseWeights.rho_pos
        ResponseWeights.rho_le_one
      have := delta2grammar_scale_lower
      linarith
    have hexp_eq : Real.exp
        (-(Real.log Constants.phi * (spectralLoad + delta2grammar))) =
          ResponseWeights.rho ^ (spectralLoad + delta2grammar) := by
      rw [Real.rpow_def_of_pos ResponseWeights.rho_pos, log_rho_eq,
        neg_mul]
    rw [hexp_eq]
    have hfac_nn : 0 ≤ 1 - Real.exp (-ε) := by
      have h : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    have hS0 := channelBudget_pos
    have hmul := mul_le_mul_of_nonneg_left hmono hS0.le
    exact mul_le_mul_of_nonneg_right hmul hfac_nn

  have hcorr := corrected_delta2_gt
  have hF_gt : (0.0000000000913 * (1 - 0.0000000000914) : ℝ) <
      1 - Real.exp (-ε) := by
    have h1 : (1 - 0.0000000000914 : ℝ) < 1 - ε := by linarith
    have h := mul_lt_mul'' hε_lo h1 (by norm_num) (by norm_num)
    linarith [hfac_ge]
  have hstep : (137.0359944 * (0.0000000000913 * (1 - 0.0000000000914)) : ℝ) <
      correctedAlphaInv delta2grammar * (1 - Real.exp (-ε)) :=
    mul_lt_mul'' hcorr hF_gt (by norm_num) (by norm_num)
  have hnum : (0.0000000125 : ℝ) <
      137.0359944 * (0.0000000000913 * (1 - 0.0000000000914)) := by norm_num
  linarith

theorem o2_below_current_window :
    o2AlphaShift < alpha_inv_CODATA_uncertainty := by
  have hu : alpha_inv_CODATA_uncertainty = (0.000000021 : ℝ) := rfl
  have h := o2AlphaShift_lt
  rw [hu]; linarith

structure SeamGrammarVerdictCert where
  canonical_misses : ¬ SeamDerivationCloses delta2grammar
  miss_low : (0.0000043 : ℝ) <
    alpha_inv_CODATA - correctedAlphaInv delta2grammar
  miss_high : alpha_inv_CODATA - correctedAlphaInv delta2grammar <
    (0.0000048 : ℝ)
  outside_window : alpha_inv_CODATA_uncertainty <
    alpha_inv_CODATA - correctedAlphaInv delta2grammar
  eleven_overshoots : alpha_inv_CODATA < correctedAlphaInv (11 * seamExcess)
  bracketing : 11 * seamExcess < closingLoad ∧ closingLoad < 12 * seamExcess
  class_no_go : ∀ n : ℕ, ¬ SeamDerivationCloses ((n : ℝ) * seamExcess)
  o2_band : (0.0000000125 : ℝ) < o2AlphaShift ∧
    o2AlphaShift < (0.0000000127 : ℝ)
  o2_below_window : o2AlphaShift < alpha_inv_CODATA_uncertainty

def seamGrammarVerdict : SeamGrammarVerdictCert where
  canonical_misses := seamGrammar_misses
  miss_low := miss_band.1
  miss_high := miss_band.2
  outside_window := miss_exceeds_codata_window
  eleven_overshoots := corrected_eleven_gt
  bracketing := closingLoad_between
  class_no_go := no_integer_seam_count_closes
  o2_band := ⟨o2AlphaShift_gt, o2AlphaShift_lt⟩
  o2_below_window := o2_below_current_window

end

end SeamGrammarVerdict
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
