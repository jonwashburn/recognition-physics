import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResidualTarget

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.LogDisplayLoadStability

open RecognitionPhysics.Derivation.Constants.AlphaGenesis
open RecognitionPhysics.Derivation.Constants.ExternalAnchors
open ResponseWeights

noncomputable section

def logDisplayStabilityConst : ℝ := 2 / (-Real.log rho)

theorem log_rho_neg : Real.log rho < 0 :=
  Real.log_neg rho_pos rho_lt_one

theorem neg_log_rho_pos : 0 < -Real.log rho :=
  neg_pos.mpr log_rho_neg

theorem logDisplayStabilityConst_pos : 0 < logDisplayStabilityConst := by
  unfold logDisplayStabilityConst
  exact div_pos (by norm_num : (0 : ℝ) < 2) neg_log_rho_pos

theorem correctedAlphaInv_pos (δ : ℝ) : 0 < correctedAlphaInv δ := by
  simp only [correctedAlphaInv, contWeight_eq_rpow]
  exact mul_pos channelBudget_pos (Real.rpow_pos_of_pos rho_pos _)

theorem offset_from_pin (z δstar : ℝ)
    (hpin : correctedAlphaInv δstar = alpha_inv_CODATA) :
    z - δstar =
      Real.log (correctedAlphaInv z / alpha_inv_CODATA) / Real.log rho := by
  have hb : (0 : ℝ) < channelBudget := channelBudget_pos
  have hα : (0 : ℝ) < alpha_inv_CODATA := alpha_inv_CODATA_pos
  have hz : (0 : ℝ) < correctedAlphaInv z := correctedAlphaInv_pos z
  have hρ0 : Real.log rho ≠ 0 := log_rho_ne_zero
  have hz_exp : correctedAlphaInv z = channelBudget * rho ^ (spectralLoad + z) := by rw [correctedAlphaInv, contWeight_eq_rpow]
  have hs_exp :
      correctedAlphaInv δstar = channelBudget * rho ^ (spectralLoad + δstar) := by rw [correctedAlphaInv, contWeight_eq_rpow]
  have hs_pow :
      rho ^ (spectralLoad + δstar) = alpha_inv_CODATA / channelBudget := by
    have hmul :
        channelBudget * rho ^ (spectralLoad + δstar) = alpha_inv_CODATA := by
      rw [← hs_exp, hpin]
    exact (eq_div_iff hb.ne').2 (by simpa [mul_comm] using hmul)
  have hz_pow :
      rho ^ (spectralLoad + z) = correctedAlphaInv z / channelBudget :=
    (eq_div_iff hb.ne').2 (by simpa [mul_comm, hz_exp] using rfl)
  have hlogz :
      (spectralLoad + z) * Real.log rho =
        Real.log (correctedAlphaInv z / channelBudget) := by
    rw [← hz_pow, Real.log_rpow rho_pos]
  have hlogs :
      (spectralLoad + δstar) * Real.log rho =
        Real.log (alpha_inv_CODATA / channelBudget) := by
    rw [← hs_pow, Real.log_rpow rho_pos]
  have hz' :
      spectralLoad + z =
        Real.log (correctedAlphaInv z / channelBudget) / Real.log rho :=
    eq_div_of_mul_eq hρ0 (by simpa [mul_comm] using hlogz)
  have hs' :
      spectralLoad + δstar =
        Real.log (alpha_inv_CODATA / channelBudget) / Real.log rho :=
    eq_div_of_mul_eq hρ0 (by simpa [mul_comm] using hlogs)
  have hlin :
      z - δstar =
        Real.log (correctedAlphaInv z / channelBudget) / Real.log rho -
          Real.log (alpha_inv_CODATA / channelBudget) / Real.log rho := by
    linarith [hz', hs']
  have hcomb :
      Real.log (correctedAlphaInv z / channelBudget) / Real.log rho -
          Real.log (alpha_inv_CODATA / channelBudget) / Real.log rho =
        (Real.log (correctedAlphaInv z / channelBudget) -
          Real.log (alpha_inv_CODATA / channelBudget)) / Real.log rho := by
    field_simp [hρ0]
  have hlog_ratio :
      Real.log (correctedAlphaInv z / channelBudget) -
          Real.log (alpha_inv_CODATA / channelBudget) =
        Real.log (correctedAlphaInv z / alpha_inv_CODATA) := by
    have h1 : correctedAlphaInv z / channelBudget ≠ 0 :=
      ne_of_gt (div_pos hz hb)
    have h2 : alpha_inv_CODATA / channelBudget ≠ 0 :=
      ne_of_gt (div_pos hα hb)
    rw [← Real.log_div h1 h2]
    congr 1
    field_simp [hb.ne', hα.ne', hz.ne']
  rw [hlin, hcomb, hlog_ratio]

theorem dist_to_pin_log (z δstar eps : ℝ)
    (hpin : correctedAlphaInv δstar = alpha_inv_CODATA)
    (hz : |Real.log (correctedAlphaInv z / alpha_inv_CODATA)| ≤ eps) :
    |z - δstar| ≤ (1 / (-Real.log rho)) * eps := by
  have hlogpos := neg_log_rho_pos
  have hoff := offset_from_pin z δstar hpin
  have habs :
      |z - δstar| =
        |Real.log (correctedAlphaInv z / alpha_inv_CODATA)| / (-Real.log rho) := by
    rw [hoff, abs_div, abs_of_neg log_rho_neg]
  have hdiv :
      |Real.log (correctedAlphaInv z / alpha_inv_CODATA)| / (-Real.log rho) ≤
        eps / (-Real.log rho) :=
    div_le_div_of_nonneg_right hz hlogpos.le
  have hrew : eps / (-Real.log rho) = (1 / (-Real.log rho)) * eps := by
    field_simp
  exact (habs ▸ hdiv).trans_eq hrew

theorem log_display_two_object_stability
    (eps x y : ℝ) (heps : 0 ≤ eps)
    (hx : |Real.log (correctedAlphaInv x / alpha_inv_CODATA)| ≤ eps)
    (hy : |Real.log (correctedAlphaInv y / alpha_inv_CODATA)| ≤ eps) :
    |x - y| ≤ logDisplayStabilityConst * eps := by

  obtain ⟨δstar, hpin, _huniq⟩ := existsUnique_closingLoad
  have hx_pin := dist_to_pin_log x δstar eps hpin hx
  have hy_pin := dist_to_pin_log y δstar eps hpin hy
  have htri : |x - y| ≤ |x - δstar| + |y - δstar| := by
    calc
      |x - y| = |(x - δstar) + (δstar - y)| := by ring_nf
      _ ≤ |x - δstar| + |δstar - y| := abs_add_le _ _
      _ = |x - δstar| + |y - δstar| := by rw [abs_sub_comm δstar y]
  have hsum :
      |x - δstar| + |y - δstar| ≤
        2 * ((1 / (-Real.log rho)) * eps) := by
    linarith [hx_pin, hy_pin]
  have hrewrite :
      2 * ((1 / (-Real.log rho)) * eps) = logDisplayStabilityConst * eps := by
    unfold logDisplayStabilityConst; ring
  exact le_trans htri (hsum.trans_eq hrewrite)

end

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.LogDisplayLoadStability
