import RecognitionPhysics.Derivation.Constants.MassLadderResiduals

namespace RecognitionPhysics.Derivation.Constants.MassMeasurementPaths

open ExternalAnchors MassLadderResiduals

noncomputable section

def massEnergyMeV (kg : ℝ) := kg * c_SI ^ 2 / (1000000 * e_SI)

theorem electron_rounding :
    electron_mass_MeV + 1.75e-12 < massEnergyMeV electron_mass_kg ∧
    massEnergyMeV electron_mass_kg < electron_mass_MeV + 1.76e-12 := by
  norm_num [electron_mass_MeV, massEnergyMeV, electron_mass_kg, c_SI, e_SI]

theorem ratios_within_tenth {x : ℝ}
    (hx : x ∈ Set.Icc electron_mass_MeV (massEnergyMeV electron_mass_kg)) :
    withinSigma (proton_mass_MeV / x) proton_electron_ratio_CODATA
        proton_electron_ratio_uncertainty 0.1 ∧
    withinSigma (x / muon_mass_MeV) electron_muon_ratio_CODATA
        electron_muon_ratio_uncertainty 0.1 := by
  have hp := electron_mass_MeV_pos.trans_le hx.1
  have hq := muon_mass_MeV_pos
  have hl := hx.1
  have hu := hx.2.trans_lt electron_rounding.2
  unfold electron_mass_MeV at hl hu
  unfold withinSigma proton_electron_ratio_CODATA proton_electron_ratio_uncertainty
    electron_muon_ratio_CODATA electron_muon_ratio_uncertainty
  rw [abs_le, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp,
    div_le_iff₀ hp, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hq, div_le_iff₀ hq]
  unfold proton_mass_MeV muon_mass_MeV
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem ladder_errors {x : ℝ}
    (hx : x ∈ Set.Icc electron_mass_MeV (massEnergyMeV electron_mass_kg)) (p e m : ℤ) :
    0.2019695 < relativeError (proton_mass_MeV / x) (p - e) ∧
    0.0390102 < relativeError (x / muon_mass_MeV) (e - m) := by
  obtain ⟨hp, he⟩ := ratios_within_tenth hx
  have h1 : within3Sigma (proton_mass_MeV / x) proton_electron_ratio_CODATA
      proton_electron_ratio_uncertainty := by
    unfold within3Sigma withinSigma proton_electron_ratio_uncertainty
    unfold withinSigma proton_electron_ratio_uncertainty at hp
    linarith
  have h2 : within3Sigma (x / muon_mass_MeV) electron_muon_ratio_CODATA
      electron_muon_ratio_uncertainty := by
    unfold within3Sigma withinSigma electron_muon_ratio_uncertainty
    unfold withinSigma electron_muon_ratio_uncertainty at he
    linarith
  obtain ⟨hb, hu⟩ := proton_electron_best h1
  obtain ⟨hc, hv⟩ := electron_muon_best h2
  constructor
  · by_cases h : p - e = 16
    · rw [h]; exact hb.1
    · exact hb.1.trans (hu _ h)
  · by_cases h : e - m = -11
    · rw [h]; exact hc.1
    · exact hc.1.trans (hv _ h)

end

end RecognitionPhysics.Derivation.Constants.MassMeasurementPaths
