import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammarVerdict

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace CorrectedEqualStepDropDiminish

open SeamGrammarVerdict
open ResponseWeights

noncomputable section

private lemma equal_step_drop_eq (ℓ h : ℝ) :
    correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h) =
      channelBudget * rho ^ (spectralLoad + ℓ) * (1 - rho ^ h) := by
  simp only [correctedAlphaInv, contWeight_eq_rpow]
  have hadd :
      rho ^ (spectralLoad + (ℓ + h)) =
        rho ^ (spectralLoad + ℓ) * rho ^ h := by
    have hrew : spectralLoad + (ℓ + h) = (spectralLoad + ℓ) + h := by ring
    rw [hrew, Real.rpow_add rho_pos]
  rw [hadd]
  ring

private lemma successive_drop_factor (ℓ h : ℝ) :
    correctedAlphaInv (ℓ + h) - correctedAlphaInv (ℓ + 2 * h) =
      (correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h)) * rho ^ h := by
  have h1 := equal_step_drop_eq ℓ h
  have h2 := equal_step_drop_eq (ℓ + h) h
  have hrew : (ℓ + h) + h = ℓ + 2 * h := by ring
  rw [hrew] at h2
  have hpow :
      rho ^ (spectralLoad + (ℓ + h)) =
        rho ^ (spectralLoad + ℓ) * rho ^ h := by
    have hrew' : spectralLoad + (ℓ + h) = (spectralLoad + ℓ) + h := by ring
    rw [hrew', Real.rpow_add rho_pos]
  calc
    correctedAlphaInv (ℓ + h) - correctedAlphaInv (ℓ + 2 * h)
        = channelBudget * rho ^ (spectralLoad + (ℓ + h)) * (1 - rho ^ h) := h2
    _ = channelBudget * (rho ^ (spectralLoad + ℓ) * rho ^ h) * (1 - rho ^ h) := by
          rw [hpow]
    _ = (channelBudget * rho ^ (spectralLoad + ℓ) * (1 - rho ^ h)) * rho ^ h := by
          ring
    _ = (correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h)) * rho ^ h := by
          rw [h1]

theorem corrected_equal_step_drop_diminishes
    (ℓ h : ℝ) (hh : 0 < h) :
    correctedAlphaInv (ℓ + h) - correctedAlphaInv (ℓ + 2 * h) <
      correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h) := by
  have hℓ1 : ℓ < ℓ + h := by linarith
  have hℓ2 : ℓ + h < ℓ + 2 * h := by linarith

  have hanti1 := corrected_strictAnti hℓ1
  have hanti2 := corrected_strictAnti hℓ2
  have hdrop0pos :
      0 < correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h) :=
    sub_pos.mpr hanti1
  have hdrop1pos :
      0 < correctedAlphaInv (ℓ + h) - correctedAlphaInv (ℓ + 2 * h) :=
    sub_pos.mpr hanti2
  have hfactor := successive_drop_factor ℓ h
  have hρh_lt1 : rho ^ h < 1 :=
    Real.rpow_lt_one rho_nonneg rho_lt_one hh
  have hscale :
      (correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h)) * rho ^ h <
        (correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h)) * 1 :=
    mul_lt_mul_of_pos_left hρh_lt1 hdrop0pos
  calc
    correctedAlphaInv (ℓ + h) - correctedAlphaInv (ℓ + 2 * h)
        = (correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h)) * rho ^ h := hfactor
    _ < (correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h)) * 1 := hscale
    _ = correctedAlphaInv ℓ - correctedAlphaInv (ℓ + h) := by ring

end

end CorrectedEqualStepDropDiminish
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
