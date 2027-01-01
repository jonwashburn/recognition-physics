import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResidualTarget

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResidualLoadStability

noncomputable section

open RecognitionPhysics.Derivation.Constants.AlphaGenesis
open RecognitionPhysics.Derivation.Constants.ExternalAnchors
open ResponseWeights

def residualStabilityConst : ℝ :=
  4 / (alpha_inv_CODATA * (-Real.log rho))

theorem residualStabilityConst_pos : 0 < residualStabilityConst := by
  have hα : (0 : ℝ) < alpha_inv_CODATA := alpha_inv_CODATA_pos
  have hlog : Real.log rho < 0 := Real.log_neg rho_pos rho_lt_one
  exact div_pos (by norm_num : (0 : ℝ) < 4)
    (mul_pos hα (neg_pos.mpr hlog))

private theorem corrected_at_closingLoad_of_parent :
    correctedAlphaInv closingLoad = alpha_inv_CODATA :=
  (corrected_eq_codata_iff closingLoad).mpr rfl

private theorem correctedAlphaInv_pos (δ : ℝ) : 0 < correctedAlphaInv δ := by
  simp only [correctedAlphaInv, contWeight_eq_rpow]
  exact mul_pos channelBudget_pos (Real.rpow_pos_of_pos rho_pos _)

private theorem load_offset_eq (δ : ℝ) :
    δ - closingLoad =
      Real.log (correctedAlphaInv δ / alpha_inv_CODATA) / Real.log rho := by
  have hb : (0 : ℝ) < channelBudget := channelBudget_pos
  have hα : (0 : ℝ) < alpha_inv_CODATA := alpha_inv_CODATA_pos
  have hf : (0 : ℝ) < correctedAlphaInv δ := correctedAlphaInv_pos δ
  have hρ0 : Real.log rho ≠ 0 := log_rho_ne_zero
  have hpin := corrected_at_closingLoad_of_parent
  have hδ_exp :
      correctedAlphaInv δ = channelBudget * rho ^ (spectralLoad + δ) := by rw [correctedAlphaInv, contWeight_eq_rpow]
  have hc_exp :
      correctedAlphaInv closingLoad =
        channelBudget * rho ^ (spectralLoad + closingLoad) := by rw [correctedAlphaInv, contWeight_eq_rpow]
  have hc_pow :
      rho ^ (spectralLoad + closingLoad) = alpha_inv_CODATA / channelBudget := by
    have hmul : channelBudget * rho ^ (spectralLoad + closingLoad) = alpha_inv_CODATA := by
      rw [← hc_exp, hpin]
    exact (eq_div_iff hb.ne').2 (by simpa [mul_comm] using hmul)
  have hδ_pow :
      rho ^ (spectralLoad + δ) = correctedAlphaInv δ / channelBudget := by
    exact (eq_div_iff hb.ne').2 (by simpa [mul_comm, hδ_exp] using rfl)
  have hlogδ :
      (spectralLoad + δ) * Real.log rho =
        Real.log (correctedAlphaInv δ / channelBudget) := by
    rw [← hδ_pow, Real.log_rpow rho_pos]
  have hlogc :
      (spectralLoad + closingLoad) * Real.log rho =
        Real.log (alpha_inv_CODATA / channelBudget) := by
    rw [← hc_pow, Real.log_rpow rho_pos]
  have hδ' :
      spectralLoad + δ =
        Real.log (correctedAlphaInv δ / channelBudget) / Real.log rho :=
    (eq_div_of_mul_eq hρ0 (by simpa [mul_comm] using hlogδ))
  have hc' :
      spectralLoad + closingLoad =
        Real.log (alpha_inv_CODATA / channelBudget) / Real.log rho :=
    (eq_div_of_mul_eq hρ0 (by simpa [mul_comm] using hlogc))
  have hlin :
      δ - closingLoad =
        Real.log (correctedAlphaInv δ / channelBudget) / Real.log rho -
          Real.log (alpha_inv_CODATA / channelBudget) / Real.log rho := by
    linarith [hδ', hc']
  have hcomb :
      Real.log (correctedAlphaInv δ / channelBudget) / Real.log rho -
          Real.log (alpha_inv_CODATA / channelBudget) / Real.log rho =
        (Real.log (correctedAlphaInv δ / channelBudget) -
          Real.log (alpha_inv_CODATA / channelBudget)) / Real.log rho := by
    field_simp [hρ0]
  have hlog_ratio :
      Real.log (correctedAlphaInv δ / channelBudget) -
          Real.log (alpha_inv_CODATA / channelBudget) =
        Real.log (correctedAlphaInv δ / alpha_inv_CODATA) := by
    have h1 : correctedAlphaInv δ / channelBudget ≠ 0 :=
      ne_of_gt (div_pos hf hb)
    have h2 : alpha_inv_CODATA / channelBudget ≠ 0 :=
      ne_of_gt (div_pos hα hb)
    rw [← Real.log_div h1 h2]
    congr 1
    field_simp [hb.ne', hα.ne', hf.ne']
  rw [hlin, hcomb, hlog_ratio]

private theorem abs_log_one_add_le_two_mul {u : ℝ}
    (hu : |u| ≤ (1 / 2 : ℝ)) (hpos : 0 < 1 + u) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu1 : |-u| < (1 : ℝ) := by
    simpa [abs_neg] using (lt_of_le_of_lt hu (by norm_num : (1 / 2 : ℝ) < 1))

  have hseries := Real.abs_log_sub_add_sum_range_le (x := -u) hu1 0
  have hle : |Real.log (1 + u)| ≤ |-u| / (1 - |-u|) := by
    simpa [Finset.sum_range_zero, sub_zero, sub_neg_eq_add] using hseries
  have hle' : |Real.log (1 + u)| ≤ |u| / (1 - |u|) := by
    simpa [abs_neg] using hle
  have hden : (0 : ℝ) < 1 - |u| := by nlinarith [abs_nonneg u, hu]
  have hmul : |u| / (1 - |u|) ≤ 2 * |u| := by
    by_cases hu0 : |u| = 0
    · simp [hu0]
    · have hupos : (0 : ℝ) < |u| := lt_of_le_of_ne (abs_nonneg u) (Ne.symm hu0)
      rw [div_le_iff₀ hden]
      nlinarith [hu]
  exact le_trans hle' hmul

private theorem dist_to_pin_le (δ eps : ℝ)
    (heps : 0 ≤ eps) (hbound : eps ≤ alpha_inv_CODATA / 2)
    (hδ : |correctedAlphaInv δ - alpha_inv_CODATA| ≤ eps) :
    |δ - closingLoad| ≤
      (2 / (alpha_inv_CODATA * (-Real.log rho))) * eps := by
  have hα : (0 : ℝ) < alpha_inv_CODATA := alpha_inv_CODATA_pos
  have hlogneg : Real.log rho < 0 := Real.log_neg rho_pos rho_lt_one
  have hlogpos : (0 : ℝ) < -Real.log rho := neg_pos.mpr hlogneg
  have hf : (0 : ℝ) < correctedAlphaInv δ := correctedAlphaInv_pos δ
  have hratio_pos : 0 < correctedAlphaInv δ / alpha_inv_CODATA := div_pos hf hα
  have habsoff :
      |δ - closingLoad| =
        |Real.log (correctedAlphaInv δ / alpha_inv_CODATA)| / (-Real.log rho) := by
    have hoffset := load_offset_eq δ
    have hρabs : |Real.log rho| = -Real.log rho := abs_of_neg hlogneg
    rw [hoffset, abs_div, hρabs]
  set u : ℝ := (correctedAlphaInv δ - alpha_inv_CODATA) / alpha_inv_CODATA
  have hone : 1 + u = correctedAlphaInv δ / alpha_inv_CODATA := by
    dsimp [u]
    field_simp [hα.ne']
    ring
  have hu_eq : |u| = |correctedAlphaInv δ - alpha_inv_CODATA| / alpha_inv_CODATA := by
    change
      |(correctedAlphaInv δ - alpha_inv_CODATA) / alpha_inv_CODATA| =
        |correctedAlphaInv δ - alpha_inv_CODATA| / alpha_inv_CODATA
    rw [abs_div, abs_of_pos hα]
  have hu_abs : |u| ≤ 1 / 2 := by
    have : |correctedAlphaInv δ - alpha_inv_CODATA| / alpha_inv_CODATA ≤
        eps / alpha_inv_CODATA :=
      div_le_div_of_nonneg_right hδ hα.le
    have hεα : eps / alpha_inv_CODATA ≤ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ hα (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hbound]
    linarith [hu_eq]
  have hpos1 : 0 < 1 + u := by simpa [hone] using hratio_pos
  have hlogu : |Real.log (1 + u)| ≤ 2 * |u| :=
    abs_log_one_add_le_two_mul hu_abs hpos1
  have hlog_bound :
      |Real.log (correctedAlphaInv δ / alpha_inv_CODATA)| ≤
        2 * (eps / alpha_inv_CODATA) := by
    have h1 :
        |Real.log (correctedAlphaInv δ / alpha_inv_CODATA)| ≤ 2 * |u| := by
      simpa [hone] using hlogu
    have h2 : |u| ≤ eps / alpha_inv_CODATA := by
      rw [hu_eq]
      exact div_le_div_of_nonneg_right hδ hα.le
    nlinarith [h1, h2]
  have hdiv :
      |Real.log (correctedAlphaInv δ / alpha_inv_CODATA)| / (-Real.log rho) ≤
        (2 * (eps / alpha_inv_CODATA)) / (-Real.log rho) :=
    div_le_div_of_nonneg_right hlog_bound hlogpos.le
  have hrew :
      (2 * (eps / alpha_inv_CODATA)) / (-Real.log rho) =
        (2 / (alpha_inv_CODATA * (-Real.log rho))) * eps := by
    field_simp [hα.ne', (ne_of_gt hlogpos)]
  calc
    |δ - closingLoad| =
        |Real.log (correctedAlphaInv δ / alpha_inv_CODATA)| / (-Real.log rho) :=
      habsoff
    _ ≤ (2 * (eps / alpha_inv_CODATA)) / (-Real.log rho) := hdiv
    _ = (2 / (alpha_inv_CODATA * (-Real.log rho))) * eps := hrew

theorem corrected_load_residual_stability
    (x y eps : ℝ) (heps : 0 ≤ eps) (hbound : eps ≤ alpha_inv_CODATA / 2)
    (hx : |correctedAlphaInv x - alpha_inv_CODATA| ≤ eps)
    (hy : |correctedAlphaInv y - alpha_inv_CODATA| ≤ eps) :
    |x - y| ≤ residualStabilityConst * eps := by
  have hxpin := dist_to_pin_le x eps heps hbound hx
  have hypin := dist_to_pin_le y eps heps hbound hy
  have htri : |x - y| ≤ |x - closingLoad| + |y - closingLoad| := by
    calc
      |x - y| = |x - closingLoad + (closingLoad - y)| := by ring_nf
      _ ≤ |x - closingLoad| + |closingLoad - y| := abs_add_le _ _
      _ = |x - closingLoad| + |y - closingLoad| := by
        rw [abs_sub_comm closingLoad y]
  have hsum :
      |x - closingLoad| + |y - closingLoad| ≤
        (4 / (alpha_inv_CODATA * (-Real.log rho))) * eps := by
    have hadd := add_le_add hxpin hypin
    have hrew :
        (2 / (alpha_inv_CODATA * (-Real.log rho))) * eps +
            (2 / (alpha_inv_CODATA * (-Real.log rho))) * eps =
          (4 / (alpha_inv_CODATA * (-Real.log rho))) * eps := by ring
    exact hrew ▸ hadd
  have hconst :
      residualStabilityConst * eps =
        (4 / (alpha_inv_CODATA * (-Real.log rho))) * eps := rfl
  calc
    |x - y| ≤ |x - closingLoad| + |y - closingLoad| := htri
    _ ≤ (4 / (alpha_inv_CODATA * (-Real.log rho))) * eps := hsum
    _ = residualStabilityConst * eps := hconst.symm

end

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResidualLoadStability
