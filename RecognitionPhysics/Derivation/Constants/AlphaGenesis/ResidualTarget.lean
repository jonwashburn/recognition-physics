import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.ExternalAnchors
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.LoopCertificate

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis

noncomputable section

open Constants.ExternalAnchors

namespace ResponseWeights

theorem rho_pos : 0 < rho := div_pos one_pos phi_pos

theorem rho_lt_one : rho < 1 := (div_lt_one phi_pos).mpr one_lt_phi

theorem rho_nonneg : 0 ≤ rho := rho_pos.le

theorem rho_le_one : rho ≤ 1 := rho_lt_one.le

theorem contWeight_eq_rpow (t : ℝ) : contWeight t = rho ^ t := by
  rw [Real.rpow_def_of_pos rho_pos, rho, one_div, Real.log_inv, neg_mul]
  rfl

end ResponseWeights

def residual : ℝ := Constants.alphaInv - alpha_inv_CODATA

theorem residual_bounds : (-0.006 : ℝ) < residual ∧ residual < (0.0031 : ℝ) := by
  unfold residual
  have hgt := alphaInv_model_bounds.1
  have hlt := alphaInv_model_bounds.2
  have hC : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
  constructor
  · rw [hC]; linarith
  · rw [hC]; linarith

theorem residual_strict_bounds : (0.0007 : ℝ) < residual ∧ residual < (0.00081 : ℝ) := by
  unfold residual
  have hc : alpha_inv_CODATA = (137.035999177 : ℝ) := rfl
  rw [hc]
  obtain ⟨hlo, hhi⟩ := alphaInv_model_bounds
  constructor <;> linarith

def correctedAlphaInv (δ₂ : ℝ) : ℝ :=
  channelBudget * ResponseWeights.contWeight (spectralLoad + δ₂)

theorem corrected_at_zero : correctedAlphaInv 0 = alphaInvGenesis := by
  unfold correctedAlphaInv alphaInvGenesis
  rw [add_zero]

def closingLoad : ℝ :=
  Real.log (alpha_inv_CODATA / channelBudget) / Real.log ResponseWeights.rho
    - spectralLoad

theorem log_rho_ne_zero : Real.log ResponseWeights.rho ≠ 0 := by
  have hneg : Real.log ResponseWeights.rho < 0 :=
    Real.log_neg ResponseWeights.rho_pos ResponseWeights.rho_lt_one
  exact ne_of_lt hneg

theorem corrected_at_closingLoad :
    correctedAlphaInv closingLoad = alpha_inv_CODATA := by
  unfold correctedAlphaInv closingLoad
  have hb : (0 : ℝ) < channelBudget := channelBudget_pos
  have hb' : channelBudget ≠ 0 := ne_of_gt hb
  have hC : (0 : ℝ) < alpha_inv_CODATA := alpha_inv_CODATA_pos
  have hratio : (0 : ℝ) < alpha_inv_CODATA / channelBudget := div_pos hC hb
  have hexp : spectralLoad +
      (Real.log (alpha_inv_CODATA / channelBudget) / Real.log ResponseWeights.rho
        - spectralLoad)
      = Real.log (alpha_inv_CODATA / channelBudget) / Real.log ResponseWeights.rho := by
    ring
  rw [hexp]
  rw [ResponseWeights.contWeight_eq_rpow]
  show channelBudget *
      ResponseWeights.rho ^
        (Real.log (alpha_inv_CODATA / channelBudget) / Real.log ResponseWeights.rho)
    = alpha_inv_CODATA
  rw [Real.rpow_def_of_pos ResponseWeights.rho_pos]
  have hlog : Real.log ResponseWeights.rho ≠ 0 := log_rho_ne_zero
  have harg : Real.log ResponseWeights.rho *
      (Real.log (alpha_inv_CODATA / channelBudget) / Real.log ResponseWeights.rho)
      = Real.log (alpha_inv_CODATA / channelBudget) := by
    field_simp
  rw [harg, Real.exp_log hratio]
  field_simp

theorem corrected_eq_codata_iff (δ₂ : ℝ) :
    correctedAlphaInv δ₂ = alpha_inv_CODATA ↔ δ₂ = closingLoad := by
  constructor
  · intro h
    have hb : (0 : ℝ) < channelBudget := channelBudget_pos
    have hkey : ResponseWeights.rho ^ (spectralLoad + δ₂) =
        ResponseWeights.rho ^ (spectralLoad + closingLoad) := by
      have h2 : correctedAlphaInv δ₂ = correctedAlphaInv closingLoad := by
        rw [h, corrected_at_closingLoad]
      unfold correctedAlphaInv at h2
      simp only [ResponseWeights.contWeight_eq_rpow] at h2
      exact mul_left_cancel₀ (ne_of_gt hb) h2

    have hexp_eq : spectralLoad + δ₂ = spectralLoad + closingLoad := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmono := Real.rpow_lt_rpow_of_exponent_gt
          ResponseWeights.rho_pos ResponseWeights.rho_lt_one hlt
        linarith [hkey.le, hkey.ge, hmono]
      · have hmono := Real.rpow_lt_rpow_of_exponent_gt
          ResponseWeights.rho_pos ResponseWeights.rho_lt_one hgt
        linarith [hkey.le, hkey.ge, hmono]
    linarith [hexp_eq]
  · intro h
    rw [h]
    exact corrected_at_closingLoad

theorem existsUnique_closingLoad :
    ∃! δ₂ : ℝ, correctedAlphaInv δ₂ = alpha_inv_CODATA := by
  refine ⟨closingLoad, corrected_at_closingLoad, ?_⟩
  intro δ h
  exact (corrected_eq_codata_iff δ).mp h

def SeamDerivationCloses (δ₂ : ℝ) : Prop :=
  correctedAlphaInv δ₂ = alpha_inv_CODATA

theorem seam_closes_iff (δ₂ : ℝ) : SeamDerivationCloses δ₂ ↔ δ₂ = closingLoad :=
  corrected_eq_codata_iff δ₂

end

end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
