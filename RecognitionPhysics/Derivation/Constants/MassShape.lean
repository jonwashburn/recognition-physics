import Mathlib
import RecognitionPhysics.Derivation.Constants.MassLadderResiduals

namespace RecognitionPhysics.Derivation.Constants.MassShape

noncomputable section

open MassLadderResiduals ExternalAnchors PhiLadder

/-- Relative error at most t, expressed through the prediction divided by its target. -/
def Band (t y : ℝ) : Prop := |y - 1| ≤ t

theorem band_iff {t y : ℝ} : Band t y ↔ 1 - t ≤ y ∧ y ≤ 1 + t := by
  rw [Band, abs_le]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- Proton and muon ratios to their nominal targets if the electron fits exactly. -/
def protonFactor : ℝ := phi ^ (16 : ℤ) / proton_electron_ratio_CODATA
def muonFactor : ℝ := phi ^ (11 : ℤ) * electron_muon_ratio_CODATA

theorem proton_bounds : 1.201969515 < protonFactor ∧ protonFactor < 1.201969522 := by
  have hp : 0 < proton_electron_ratio_CODATA := by norm_num [proton_electron_ratio_CODATA]
  rw [protonFactor, lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold proton_electron_ratio_CODATA
  obtain ⟨hl, hu⟩ := high_powers.2
  constructor <;> linarith

theorem muon_bounds : 0.962454307 < muonFactor ∧ muonFactor < 0.962454311 := by
  have he : muonFactor = electron_muon_ratio_CODATA / phi ^ (-11 : ℤ) := by
    rw [muonFactor, zpow_neg, div_inv_eq_mul, mul_comm]
  have hp := zpow_pos phi_pos (-11 : ℤ)
  rw [he, lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold electron_muon_ratio_CODATA
  obtain ⟨hl, hu⟩ := low_powers.2
  constructor <;> linarith

theorem order : 0 < muonFactor ∧ muonFactor < 1 ∧ 1 < protonFactor := by
  obtain ⟨hl, hu⟩ := muon_bounds
  exact ⟨by linarith, by linarith, by linarith [proton_bounds.1]⟩

/-- Balance the proton excess against the muon deficit. -/
def balance : ℝ := 2 / (protonFactor + muonFactor)
def floorError : ℝ := (protonFactor - muonFactor) / (protonFactor + muonFactor)

theorem balanced :
    balance * protonFactor = 1 + floorError ∧ balance * muonFactor = 1 - floorError := by
  have h : 0 < protonFactor + muonFactor := by linarith [order.1, order.2.2]
  unfold balance floorError
  constructor <;> field_simp <;> ring

theorem numeric :
    (0.92403343 < balance ∧ balance < 0.92403345) ∧
    (0.11066002 < floorError ∧ floorError < 0.11066004) := by
  have h : 0 < protonFactor + muonFactor := by linarith [order.1, order.2.2]
  obtain ⟨hl, hu⟩ := proton_bounds
  obtain ⟨hlm, hum⟩ := muon_bounds
  unfold balance floorError
  simp only [lt_div_iff₀ h, div_lt_iff₀ h]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end

end RecognitionPhysics.Derivation.Constants.MassShape
