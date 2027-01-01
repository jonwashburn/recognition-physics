import RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaReportedExitRateComparisonProbe
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaCheckpointRateBandCoverageProbe

open AlphaReportedExitRateComparisonProbe

def reportedPostEveryTickRate : ℝ := 1

noncomputable def reportedHomogeneousSaturatedRate : ℝ :=
  2 / RecognitionPhysics.Derivation.Constants.phi ^ 2

def reportedRateWindowUpper : ℚ := 88 / 100

def InReportedConditionalRateWindow (rho : ℝ) : Prop :=
  (reportedRateWindowLower : ℝ) ≤ rho ∧ rho ≤ (reportedRateWindowUpper : ℝ)

theorem post_every_tick_above_reported_window :
    (reportedRateWindowUpper : ℝ) < reportedPostEveryTickRate := by
  norm_num [reportedRateWindowUpper, reportedPostEveryTickRate]

theorem homogeneous_saturation_below_reported_window :
    reportedHomogeneousSaturatedRate < (reportedRateWindowLower : ℝ) := by
  have hsq : (0 : ℝ) < RecognitionPhysics.Derivation.Constants.phi ^ 2 :=
    sq_pos_of_pos RecognitionPhysics.Derivation.Constants.phi_pos
  have hbound :
      (50 : ℝ) < 21 * RecognitionPhysics.Derivation.Constants.phi ^ 2 := by
    rw [RecognitionPhysics.Derivation.Constants.phi_sq_eq]
    nlinarith [RecognitionPhysics.Derivation.Constants.phi_gt_onePointSixOne]
  have hdiv :
      2 / RecognitionPhysics.Derivation.Constants.phi ^ 2 < (21 : ℝ) / 25 :=
    (div_lt_iff₀ hsq).2 (by nlinarith [hbound])
  calc
    reportedHomogeneousSaturatedRate =
        2 / RecognitionPhysics.Derivation.Constants.phi ^ 2 := rfl
    _ < (21 : ℝ) / 25 := hdiv
    _ = (reportedRateWindowLower : ℝ) := by
      norm_num [reportedRateWindowLower]

theorem max_entropy_report_below_reported_window :
    (reportedMaxEntropyExitRate : ℝ) < (reportedRateWindowLower : ℝ) := by
  exact_mod_cast reported_maxEntropy_rate_below_window

theorem all_three_reported_rates_outside_conditional_window :
    ¬ InReportedConditionalRateWindow reportedPostEveryTickRate ∧
    ¬ InReportedConditionalRateWindow reportedHomogeneousSaturatedRate ∧
    ¬ InReportedConditionalRateWindow (reportedMaxEntropyExitRate : ℝ) := by
  constructor
  · intro h
    exact (not_lt_of_ge h.2) post_every_tick_above_reported_window
  constructor
  · intro h
    exact (not_lt_of_ge h.1) homogeneous_saturation_below_reported_window
  · intro h
    exact (not_lt_of_ge h.1) max_entropy_report_below_reported_window

def reportedMeasuredInverse : ℚ := 137035999177 / 1000000000
def reportedPostTickTwoLoopInverse : ℚ := 13729 / 100
def reportedPostTickMonteCarloInverse : ℚ := 13733 / 100

theorem reported_post_tick_inverse_above_measurement :
    reportedMeasuredInverse < reportedPostTickTwoLoopInverse ∧
    reportedMeasuredInverse < reportedPostTickMonteCarloInverse := by
  norm_num [reportedMeasuredInverse, reportedPostTickTwoLoopInverse,
    reportedPostTickMonteCarloInverse]

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaCheckpointRateBandCoverageProbe
