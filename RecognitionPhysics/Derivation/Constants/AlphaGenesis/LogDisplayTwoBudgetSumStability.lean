import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.LogDisplayLoadStability

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.LogDisplayTwoBudgetSumStability

open RecognitionPhysics.Derivation.Constants.AlphaGenesis
open RecognitionPhysics.Derivation.Constants.AlphaGenesis.LogDisplayLoadStability
open RecognitionPhysics.Derivation.Constants.ExternalAnchors
open ResponseWeights

noncomputable section

theorem log_display_two_budget_sum_stability
    (epsx epsy x y : ℝ) (hx0 : 0 ≤ epsx) (hy0 : 0 ≤ epsy)
    (hx : |Real.log (correctedAlphaInv x / alpha_inv_CODATA)| ≤ epsx)
    (hy : |Real.log (correctedAlphaInv y / alpha_inv_CODATA)| ≤ epsy) :
    |x - y| ≤ (logDisplayStabilityConst / 2) * (epsx + epsy) := by
  by_cases hEq : epsx = epsy
  ·
    have hy' : |Real.log (correctedAlphaInv y / alpha_inv_CODATA)| ≤ epsx := by
      simpa [hEq] using hy
    have hP := log_display_two_object_stability epsx x y hx0 hx hy'
    have hrew :
        (logDisplayStabilityConst / 2) * (epsx + epsy) =
          logDisplayStabilityConst * epsx := by
      rw [hEq]; ring
    exact hP.trans_eq hrew.symm
  ·
    obtain ⟨δstar, hpin, _huniq⟩ := existsUnique_closingLoad
    have hx_pin := dist_to_pin_log x δstar epsx hpin hx
    have hy_pin := dist_to_pin_log y δstar epsy hpin hy
    have htri : |x - y| ≤ |x - δstar| + |y - δstar| := by
      calc
        |x - y| = |(x - δstar) + (δstar - y)| := by ring_nf
        _ ≤ |x - δstar| + |δstar - y| := abs_add_le _ _
        _ = |x - δstar| + |y - δstar| := by rw [abs_sub_comm δstar y]
    have hhalf : (1 / (-Real.log rho)) = logDisplayStabilityConst / 2 := by
      unfold logDisplayStabilityConst; ring
    have hx' : |x - δstar| ≤ (logDisplayStabilityConst / 2) * epsx := by
      rw [← hhalf]; exact hx_pin
    have hy' : |y - δstar| ≤ (logDisplayStabilityConst / 2) * epsy := by
      rw [← hhalf]; exact hy_pin
    have hsum := add_le_add hx' hy'
    have hmul :
        (logDisplayStabilityConst / 2) * epsx + (logDisplayStabilityConst / 2) * epsy =
          (logDisplayStabilityConst / 2) * (epsx + epsy) := by ring
    exact le_trans htri (hsum.trans_eq hmul)

end

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.LogDisplayTwoBudgetSumStability
