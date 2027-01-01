import RecognitionPhysics.Derivation.Constants.LoopRateLaw
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaCheckpointRateBandCoverageProbe
import RecognitionPhysics.Derivation.Constants.ExternalAnchors

namespace RecognitionPhysics.Derivation.Constants.LoopRateCalibration

open AlphaGenesis AlphaGenesis.AlphaCorrectionCorrespondenceProbe AlphaGenesis.AlphaStatus
open AlphaGenesis.AlphaCheckpointRateBandCoverageProbe AlphaGenesis.AlphaReportedExitRateComparisonProbe
open ExternalAnchors LoopRateLaw

noncomputable section

theorem kinematic_root :
    ∃ r : ℝ, 0.838506815 < r ∧ r < 0.838506816 ∧
      ∀ s : ℝ, 0 ≤ s → (kinematicLatticeNumericalMatch s ↔ s = r) := by
  apply unique_rate (by norm_num) (by norm_num)
  · exact (upper _).trans (lt_trans (by norm_num [approximate, kernel]) kinematic_interval.1)
  · exact kinematic_interval.2.trans (lt_trans (by norm_num [approximate, kernel]) (lower _))

theorem measured_root :
    ∃ r : ℝ, 0.879140439 < r ∧ r < 0.879140440 ∧
      ∀ s : ℝ, 0 ≤ s → (loopDressedLatticeInverse s = alpha_inv_CODATA ↔ s = r) := by
  apply unique_rate (by norm_num) (by norm_num)
  · exact (upper _).trans (by norm_num [approximate, kernel, alpha_inv_CODATA])
  · exact lt_trans (by norm_num [approximate, kernel, alpha_inv_CODATA]) (lower _)

def Fits (r : ℝ) :=
  within3Sigma (loopDressedLatticeInverse r) alpha_inv_CODATA alpha_inv_CODATA_uncertainty

theorem fits_iff (r : ℝ) :
    Fits r ↔ 137.035999114 ≤ loopDressedLatticeInverse r ∧
              loopDressedLatticeInverse r ≤ 137.035999240 := by
  unfold Fits within3Sigma withinSigma alpha_inv_CODATA alpha_inv_CODATA_uncertainty
  rw [abs_le]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem fit_requires {r : ℝ} (hr : 0 ≤ r) (h : Fits r) :
    0.879140408 < r ∧ r < 0.879140472 := by
  obtain ⟨hx, hy⟩ := (fits_iff r).mp h
  constructor
  · by_contra! hl
    have h1 : loopDressedLatticeInverse r ≤ loopDressedLatticeInverse 0.879140408 :=
      hl.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun e => (loop_increasing hr e).le)
    exact (h1.trans_lt ((upper _).trans (by norm_num [approximate, kernel]))).not_ge hx
  · by_contra! hu
    have h1 : loopDressedLatticeInverse 0.879140472 ≤ loopDressedLatticeInverse r :=
      hu.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun e => (loop_increasing (by norm_num) e).le)
    exact ((lt_trans (by norm_num [approximate, kernel]) (lower _)).trans_le h1).not_ge hy

theorem fit_sufficient {r : ℝ} (hr : 0.879140409 ≤ r) (hs : r ≤ 0.879140471) : Fits r := by
  apply (fits_iff r).mpr
  constructor
  · have h : loopDressedLatticeInverse 0.879140409 ≤ loopDressedLatticeInverse r :=
      hr.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun e => (loop_increasing (by norm_num) e).le)
    exact ((lt_trans (by norm_num [approximate, kernel]) (lower _)).trans_le h).le
  · have h : loopDressedLatticeInverse r ≤ loopDressedLatticeInverse 0.879140471 :=
      hs.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun e => (loop_increasing (by linarith) e).le)
    exact (h.trans_lt ((upper _).trans (by norm_num [approximate, kernel]))).le

theorem fit_in_reported_window {r : ℝ} (hr : 0 ≤ r) (h : Fits r) :
    InReportedConditionalRateWindow r := by
  obtain ⟨hl, hu⟩ := fit_requires hr h
  norm_num [InReportedConditionalRateWindow, reportedRateWindowLower, reportedRateWindowUpper]
  constructor <;> linarith

theorem kinematic_outside_reported_window {r : ℝ} (h : kinematicLatticeNumericalMatch r) :
    ¬ InReportedConditionalRateWindow r := by
  intro hw
  have hl := hw.1
  norm_num [reportedRateWindowLower] at hl
  obtain ⟨s, _, hu, he⟩ := kinematic_root
  have ht := (he r (by linarith)).mp h
  linarith

theorem three_reported_rates_fail :
    ¬ Fits reportedPostEveryTickRate ∧ ¬ Fits reportedHomogeneousSaturatedRate ∧
    ¬ Fits (reportedMaxEntropyExitRate : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := all_three_reported_rates_outside_conditional_window
  refine ⟨fun h => h1 (fit_in_reported_window ?_ h),
    fun h => h2 (fit_in_reported_window ?_ h), fun h => h3 (fit_in_reported_window ?_ h)⟩
  · norm_num [reportedPostEveryTickRate]
  · unfold reportedHomogeneousSaturatedRate
    positivity
  · norm_num [reportedMaxEntropyExitRate]

theorem every_tick_interval :
    137.29265227 < loopDressedLatticeInverse reportedPostEveryTickRate ∧
    loopDressedLatticeInverse reportedPostEveryTickRate < 137.29265228 := by
  exact ⟨lt_trans (by norm_num [approximate, kernel, reportedPostEveryTickRate]) (lower _),
    (upper _).trans (by norm_num [approximate, kernel, reportedPostEveryTickRate])⟩

end

end RecognitionPhysics.Derivation.Constants.LoopRateCalibration
