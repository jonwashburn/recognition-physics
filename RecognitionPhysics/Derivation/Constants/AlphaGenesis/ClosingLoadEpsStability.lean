import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResidualTarget

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ClosingLoadEpsStability

open RecognitionPhysics.Derivation.Constants.AlphaGenesis
open RecognitionPhysics.Derivation.Constants.ExternalAnchors
open ResponseWeights

noncomputable section

def stabilityConst : ℝ :=
  4 / (alpha_inv_CODATA * (-Real.log rho))

theorem log_rho_neg : Real.log rho < 0 :=
  Real.log_neg rho_pos rho_lt_one

theorem neg_log_rho_pos : 0 < -Real.log rho :=
  neg_pos.mpr log_rho_neg

theorem stabilityConst_pos : 0 < stabilityConst := by
  unfold stabilityConst
  apply div_pos
  · norm_num
  · exact mul_pos alpha_inv_CODATA_pos neg_log_rho_pos

theorem corrected_log_form (v : ℝ) (hv : 0 < v) :
    correctedAlphaInv
        (Real.log (v / channelBudget) / Real.log rho - spectralLoad) = v := by
  simp only [correctedAlphaInv, contWeight_eq_rpow]
  have hb : (0 : ℝ) < channelBudget := channelBudget_pos
  have hratio : (0 : ℝ) < v / channelBudget := div_pos hv hb
  have hexp :
      spectralLoad +
        (Real.log (v / channelBudget) / Real.log rho - spectralLoad) =
        Real.log (v / channelBudget) / Real.log rho := by ring
  rw [hexp]
  change channelBudget * rho ^ (Real.log (v / channelBudget) / Real.log rho) = v
  rw [Real.rpow_def_of_pos rho_pos]
  have harg :
      Real.log rho * Real.log (v / channelBudget) / Real.log rho =
        Real.log (v / channelBudget) :=
    mul_div_cancel_left₀ _ log_rho_ne_zero

  have harg' :
      Real.log rho * (Real.log (v / channelBudget) / Real.log rho) =
        Real.log (v / channelBudget) := by
    simpa [mul_div_assoc] using harg
  rw [harg', Real.exp_log hratio]
  field_simp

theorem correctedAlphaInv_injective {u v : ℝ}
    (h : correctedAlphaInv u = correctedAlphaInv v) : u = v := by
  have hb : (0 : ℝ) < channelBudget := channelBudget_pos
  have h1 : rho ^ (spectralLoad + u) = rho ^ (spectralLoad + v) := by
    simp only [correctedAlphaInv, contWeight_eq_rpow] at h
    exact mul_left_cancel₀ (ne_of_gt hb) h
  have hexp : spectralLoad + u = spectralLoad + v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := Real.rpow_lt_rpow_of_exponent_gt rho_pos rho_lt_one hlt
      linarith [h1.le, h1.ge, hmono]
    · have hmono := Real.rpow_lt_rpow_of_exponent_gt rho_pos rho_lt_one hgt
      linarith [h1.le, h1.ge, hmono]
  linarith

theorem load_of_value (z : ℝ) :
    z = Real.log (correctedAlphaInv z / channelBudget) / Real.log rho - spectralLoad := by
  have hz : 0 < correctedAlphaInv z := by
    simp only [correctedAlphaInv, contWeight_eq_rpow]
    exact mul_pos channelBudget_pos (Real.rpow_pos_of_pos rho_pos _)
  exact correctedAlphaInv_injective (corrected_log_form _ hz).symm

theorem abs_log_ratio_bound (a c eps : ℝ)
    (hc : 0 < c) (heps : 0 ≤ eps) (heps_lt : eps < c / 2)
    (ha : |a - c| ≤ eps) :
    |Real.log (a / c)| ≤ (2 / c) * eps := by
  have ha_pos : 0 < a := by
    have := (abs_le.mp ha).1
    linarith
  have hratio_pos : 0 < a / c := div_pos ha_pos hc
  rcases lt_trichotomy a c with hlt | heq | hgt
  ·
    have hneg : Real.log (a / c) < 0 :=
      Real.log_neg hratio_pos ((div_lt_one hc).mpr hlt)
    have hrewrite : |Real.log (a / c)| = Real.log (c / a) := by
      rw [abs_of_neg hneg, ← Real.log_inv, inv_div]
    have heq' : c / a = 1 + (c - a) / a := by
      field_simp
      ring
    have hpos1 : 0 < 1 + (c - a) / a := by
      rw [← heq']
      exact div_pos hc ha_pos
    have hlog_le : Real.log (c / a) ≤ (c - a) / a := by
      rw [heq']
      have := Real.log_le_sub_one_of_pos hpos1
      linarith
    have hnum : c - a ≤ eps := by
      have := (abs_le.mp ha).1
      linarith
    have ha_ge : c / 2 < a := by
      have := (abs_le.mp ha).1
      linarith
    have hle1 : (c - a) / a ≤ eps / a :=
      div_le_div_of_nonneg_right hnum (le_of_lt ha_pos)
    have hle2 : eps / a ≤ eps / (c / 2) :=
      div_le_div_of_nonneg_left heps (by linarith : (0 : ℝ) < c / 2)
        (le_of_lt ha_ge)
    have hle3 : eps / (c / 2) = (2 / c) * eps := by
      field_simp
    rw [hrewrite]
    linarith [hlog_le, hle1, hle2, hle3]
  ·
    simp [heq, abs_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hc)) heps
  ·
    have hnonneg : 0 ≤ Real.log (a / c) :=
      Real.log_nonneg ((one_le_div hc).mpr (le_of_lt hgt))
    have heq' : a / c = 1 + (a - c) / c := by
      field_simp
      ring
    have hpos1 : 0 < 1 + (a - c) / c := by
      rw [← heq']; exact hratio_pos
    have hlog_le : Real.log (a / c) ≤ (a - c) / c := by
      rw [heq']
      have := Real.log_le_sub_one_of_pos hpos1
      linarith
    have hnum : a - c ≤ eps := (abs_le.mp ha).2
    have hle1 : (a - c) / c ≤ eps / c :=
      div_le_div_of_nonneg_right hnum (le_of_lt hc)
    have hle2 : eps / c ≤ (2 / c) * eps := by
      have : (1 : ℝ) ≤ 2 := by norm_num
      calc
        eps / c = (1 / c) * eps := by ring
        _ ≤ (2 / c) * eps :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right this (le_of_lt hc)) heps
    rw [abs_of_nonneg hnonneg]
    exact (hlog_le.trans hle1).trans hle2

theorem dist_to_pin (z δstar eps : ℝ)
    (heps : 0 ≤ eps) (heps_lt : eps < alpha_inv_CODATA / 2)
    (hpin : correctedAlphaInv δstar = alpha_inv_CODATA)
    (hz : |correctedAlphaInv z - alpha_inv_CODATA| ≤ eps) :
    |z - δstar| ≤ (2 / (alpha_inv_CODATA * (-Real.log rho))) * eps := by
  set C : ℝ := alpha_inv_CODATA
  set a : ℝ := correctedAlphaInv z
  have hC : 0 < C := alpha_inv_CODATA_pos
  have ha_pos : 0 < a := by
    have := (abs_le.mp hz).1
    linarith
  have hb : 0 < channelBudget := channelBudget_pos
  have hz_form := load_of_value z
  have hstar_form :
      δstar = Real.log (C / channelBudget) / Real.log rho - spectralLoad := by
    have hval := corrected_log_form C hC
    apply correctedAlphaInv_injective
    rw [hpin, hval]
  have haB : 0 < a / channelBudget := div_pos ha_pos hb
  have hCB : 0 < C / channelBudget := div_pos hC hb
  have hlogs :
      Real.log (a / channelBudget) - Real.log (C / channelBudget) =
        Real.log (a / C) := by
    have := Real.log_div haB.ne' hCB.ne'

    have hquot : (a / channelBudget) / (C / channelBudget) = a / C := by
      field_simp
    rw [← this, hquot]
  have hdiff : z - δstar = Real.log (a / C) / Real.log rho := by
    rw [hz_form, hstar_form]
    have hne := log_rho_ne_zero
    have hcancel :
        Real.log (a / channelBudget) / Real.log rho - spectralLoad -
            (Real.log (C / channelBudget) / Real.log rho - spectralLoad) =
          (Real.log (a / channelBudget) - Real.log (C / channelBudget)) /
            Real.log rho := by
      field_simp [hne]
      ring
    rw [hcancel, hlogs]
  have habs : |z - δstar| = |Real.log (a / C)| / (-Real.log rho) := by
    rw [hdiff, abs_div, abs_of_neg log_rho_neg]
  have hbound := abs_log_ratio_bound a C eps hC heps heps_lt hz
  rw [habs]
  have hstep :
      |Real.log (a / C)| / (-Real.log rho) ≤
        ((2 / C) * eps) / (-Real.log rho) :=
    div_le_div_of_nonneg_right hbound (le_of_lt neg_log_rho_pos)
  have hrew :
      ((2 / C) * eps) / (-Real.log rho) =
        (2 / (C * (-Real.log rho))) * eps := by
    field_simp
  exact hstep.trans_eq hrew

theorem closingLoad_eps_two_object_stability
    (eps : ℝ) (heps : 0 ≤ eps) (heps_lt : eps < alpha_inv_CODATA / 2)
    (x y : ℝ)
    (hx : |correctedAlphaInv x - alpha_inv_CODATA| ≤ eps)
    (hy : |correctedAlphaInv y - alpha_inv_CODATA| ≤ eps) :
    |x - y| ≤ stabilityConst * eps := by

  obtain ⟨δstar, hpin, _huniq⟩ := existsUnique_closingLoad
  have hx_pin := dist_to_pin x δstar eps heps heps_lt hpin hx
  have hy_pin := dist_to_pin y δstar eps heps heps_lt hpin hy
  have htri : |x - y| ≤ |x - δstar| + |y - δstar| := by
    calc
      |x - y| = |(x - δstar) + (δstar - y)| := by ring_nf
      _ ≤ |x - δstar| + |δstar - y| := abs_add_le _ _
      _ = |x - δstar| + |y - δstar| := by rw [abs_sub_comm δstar y]
  have hsum :
      |x - δstar| + |y - δstar| ≤
        2 * ((2 / (alpha_inv_CODATA * (-Real.log rho))) * eps) := by
    linarith [hx_pin, hy_pin]
  have hrewrite :
      2 * ((2 / (alpha_inv_CODATA * (-Real.log rho))) * eps) =
        stabilityConst * eps := by
    unfold stabilityConst; ring
  exact le_trans htri (hsum.trans_eq hrewrite)

end

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ClosingLoadEpsStability
