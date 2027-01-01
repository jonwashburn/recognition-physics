import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.ExternalAnchors
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResidualTarget

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis

noncomputable section

open Constants.ExternalAnchors

def loadFor (T : ℝ) : ℝ :=
  Real.log (T / channelBudget) / Real.log ResponseWeights.rho
    - spectralLoad

theorem closingLoad_eq_loadFor : closingLoad = loadFor alpha_inv_CODATA := rfl

theorem corrected_at_loadFor {T : ℝ} (hT : 0 < T) :
    correctedAlphaInv (loadFor T) = T := by
  unfold correctedAlphaInv loadFor
  have hb : (0 : ℝ) < channelBudget := channelBudget_pos
  have hratio : (0 : ℝ) < T / channelBudget := div_pos hT hb
  have hexp : spectralLoad +
      (Real.log (T / channelBudget) / Real.log ResponseWeights.rho
        - spectralLoad)
      = Real.log (T / channelBudget) / Real.log ResponseWeights.rho := by
    ring
  rw [hexp, ResponseWeights.contWeight_eq_rpow]
  show channelBudget *
      ResponseWeights.rho ^
        (Real.log (T / channelBudget) / Real.log ResponseWeights.rho)
    = T
  rw [Real.rpow_def_of_pos ResponseWeights.rho_pos]
  have hlog : Real.log ResponseWeights.rho ≠ 0 := log_rho_ne_zero
  have harg : Real.log ResponseWeights.rho *
      (Real.log (T / channelBudget) / Real.log ResponseWeights.rho)
      = Real.log (T / channelBudget) := by
    field_simp
  rw [harg, Real.exp_log hratio]
  field_simp

theorem delta_kappa_gt : (-0.0034 : ℝ) < delta_kappa := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi5 : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 := by gcongr
  have hden_pos : (0 : ℝ) < 102 * Real.pi ^ 5 := by
    have := Real.pi_pos
    positivity
  have hden_lo : (31213 : ℝ) < 102 * Real.pi ^ 5 := by
    have h0 : (31213 : ℝ) < 102 * (3.141592 : ℝ) ^ 5 := by norm_num
    nlinarith
  show (-0.0034 : ℝ) < -(103 : ℝ) / (102 * Real.pi ^ 5)
  rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ hden_pos]
  nlinarith [hden_lo]

theorem delta_kappa_lt : delta_kappa < (-0.0032 : ℝ) := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi5 : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 := by gcongr
  have hden_hi : (102 : ℝ) * Real.pi ^ 5 < 31215 := by
    have h0 : (102 : ℝ) * (3.141593 : ℝ) ^ 5 < 31215 := by norm_num
    nlinarith
  have hden_pos : (0 : ℝ) < 102 * Real.pi ^ 5 := by positivity
  show -(103 : ℝ) / (102 * Real.pi ^ 5) < (-0.0032 : ℝ)
  rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hden_pos]
  nlinarith [hden_hi]

def seamCandidateValue : ℝ := Constants.alphaInv + delta_kappa

def seamCandidateLoad : ℝ := loadFor seamCandidateValue

theorem seamCandidateValue_pos : 0 < seamCandidateValue := by
  unfold seamCandidateValue
  have h1 := alphaInv_model_bounds.1
  have h2 : (-0.0034 : ℝ) < delta_kappa := delta_kappa_gt
  linarith

theorem corrected_at_seamCandidate :
    correctedAlphaInv seamCandidateLoad = seamCandidateValue :=
  corrected_at_loadFor seamCandidateValue_pos

theorem seamCandidateValue_lt_codata : seamCandidateValue < alpha_inv_CODATA := by
  unfold seamCandidateValue
  have h1 := alphaInv_model_bounds.2
  have h2 : delta_kappa < (-0.0032 : ℝ) := delta_kappa_lt
  have hC : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
  rw [hC]
  linarith

theorem seam_candidate_fails : ¬ SeamDerivationCloses seamCandidateLoad := by
  intro hcontra
  have h : correctedAlphaInv seamCandidateLoad = alpha_inv_CODATA := hcontra
  rw [corrected_at_seamCandidate] at h
  exact absurd h (ne_of_lt seamCandidateValue_lt_codata)

theorem seamCandidateLoad_ne_closingLoad : seamCandidateLoad ≠ closingLoad := by
  intro hcontra
  exact seam_candidate_fails ((seam_closes_iff seamCandidateLoad).mpr hcontra)

structure SeamCandidateTestCert where

  conversion_exact : correctedAlphaInv seamCandidateLoad = seamCandidateValue

  candidate_misses : seamCandidateValue < alpha_inv_CODATA

  candidate_fails : ¬ SeamDerivationCloses seamCandidateLoad

  not_closing : seamCandidateLoad ≠ closingLoad

def seamCandidateTestCert : SeamCandidateTestCert where
  conversion_exact := corrected_at_seamCandidate
  candidate_misses := seamCandidateValue_lt_codata
  candidate_fails := seam_candidate_fails
  not_closing := seamCandidateLoad_ne_closingLoad

end

end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
