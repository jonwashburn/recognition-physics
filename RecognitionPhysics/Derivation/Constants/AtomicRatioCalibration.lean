import RecognitionPhysics.Derivation.Constants.HartreeRydbergScoreCard
import RecognitionPhysics.Derivation.Constants.AlphaInputIntervals
import RecognitionPhysics.Derivation.Constants.ExternalAnchors

namespace RecognitionPhysics.Derivation.Constants.AtomicRatioCalibration

open AlphaInputIntervals ExternalAnchors HartreeRydbergScoreCard

noncomputable section

theorem reference_reciprocal {x : ℝ} (h : within3Sigma x alpha_CODATA alpha_CODATA_uncertainty) :
    within3Sigma (1 / x) alpha_inv_CODATA alpha_inv_CODATA_uncertainty := by
  unfold within3Sigma withinSigma alpha_CODATA alpha_CODATA_uncertainty at h
  rw [abs_le] at h
  have hp : 0 < x := by linarith
  unfold within3Sigma withinSigma alpha_inv_CODATA alpha_inv_CODATA_uncertainty
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

theorem direct_coupling :
    0.00729731172981 < alpha ∧ alpha < 0.00729731172983 := by
  obtain ⟨hl, hu⟩ := exponential_interval
  have hp : 0 < alphaInv := by linarith
  rw [alpha, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem direct_discrepancy :
    37122 < (alpha_CODATA - alpha) / alpha_CODATA_uncertainty ∧
    (alpha_CODATA - alpha) / alpha_CODATA_uncertainty < 37123 := by
  have hp : 0 < alpha_CODATA_uncertainty := by norm_num [alpha_CODATA_uncertainty]
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold alpha_CODATA alpha_CODATA_uncertainty
  constructor <;> linarith [direct_coupling.1, direct_coupling.2]

theorem common_factor (x : ℝ) (hx : 0 < x) :
    row_hartree_over_rest / (1 / x ^ 2) = (x / alphaInv) ^ 2 ∧
    row_rydberg_over_rest / (1 / (2 * x ^ 2)) = (x / alphaInv) ^ 2 ∧
    row_bohr_over_reduced_compton / x = (x / alphaInv)⁻¹ := by
  rw [row_hartree_over_rest_eq, row_rydberg_over_rest_eq, row_bohr_over_reduced_compton_eq]
  have hp : 0 < alphaInv := by linarith [exponential_interval.1]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

def energyDeficit (x : ℝ) := 1000000 * (1 - row_hartree_over_rest / (1 / x ^ 2))

def rydbergDeficit (x : ℝ) := 1000000 * (1 - row_rydberg_over_rest / (1 / (2 * x ^ 2)))

def lengthExcess (x : ℝ) := 1000000 * (row_bohr_over_reduced_compton / x - 1)

theorem ratio_errors {x : ℝ}
    (h : within3Sigma x alpha_inv_CODATA alpha_inv_CODATA_uncertainty) :
    energyDeficit x = rydbergDeficit x ∧
    11.1906 < energyDeficit x ∧ energyDeficit x < 11.1925 ∧
    5.5953 < lengthExcess x ∧ lengthExcess x < 5.5963 := by
  unfold within3Sigma withinSigma alpha_inv_CODATA alpha_inv_CODATA_uncertainty at h
  rw [abs_le] at h
  obtain ⟨hl, hu⟩ := exponential_interval
  have hx : 0 < x := by linarith
  have hp : 0 < alphaInv := by linarith
  obtain ⟨he, hr, _⟩ := common_factor x hx
  rw [energyDeficit, rydbergDeficit, he, hr, lengthExcess, row_bohr_over_reduced_compton_eq]
  have hlo : 0.99999440374 < x / alphaInv := (lt_div_iff₀ hp).mpr (by linarith)
  have hhi : x / alphaInv < 0.99999440467 := (div_lt_iff₀ hp).mpr (by linarith)
  have hs := pow_le_pow_left₀ (by norm_num) hlo.le 2
  have ht := pow_le_pow_left₀ (div_nonneg hx.le hp.le) hhi.le 2
  have ha : 1.0000055953 < alphaInv / x := (lt_div_iff₀ hx).mpr (by linarith)
  have hb : alphaInv / x < 1.0000055963 := (div_lt_iff₀ hx).mpr (by linarith)
  exact ⟨rfl, by linarith, by linarith, by linarith, by linarith⟩

theorem direct_ratio_errors {y : ℝ}
    (h : within3Sigma y alpha_CODATA alpha_CODATA_uncertainty) :
    energyDeficit (1 / y) = rydbergDeficit (1 / y) ∧
    11.1906 < energyDeficit (1 / y) ∧ energyDeficit (1 / y) < 11.1925 ∧
    5.5953 < lengthExcess (1 / y) ∧ lengthExcess (1 / y) < 5.5963 :=
  ratio_errors (reference_reciprocal h)

end

end RecognitionPhysics.Derivation.Constants.AtomicRatioCalibration
