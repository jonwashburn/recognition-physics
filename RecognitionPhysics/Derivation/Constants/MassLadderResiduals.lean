import RecognitionPhysics.Derivation.Constants.ExternalAnchors
import RecognitionPhysics.Derivation.Constants.MassRungRatios
import RecognitionPhysics.Derivation.Constants.PhiTightBracket

namespace RecognitionPhysics.Derivation.Constants.MassLadderResiduals

open ExternalAnchors PhiLadder ElectronRung MassRungRatios

noncomputable section

def relativeError (x : ℝ) (n : ℤ) : ℝ := |phi ^ n - x| / x

theorem nearest_upper {x : ℝ} {n : ℤ} (hx : 0 < x)
    (hl : phi ^ (n - 1) + phi ^ n < 2 * x) (hu : x < phi ^ n) :
    ∀ m : ℤ, m ≠ n → relativeError x n < relativeError x m := by
  intro m hm
  unfold relativeError
  apply (div_lt_div_iff_of_pos_right hx).mpr
  rw [abs_of_pos (sub_pos.mpr hu)]
  rcases lt_or_gt_of_ne hm with h | h
  · have hp := zpow_le_zpow_right₀ one_lt_phi.le (show m ≤ n - 1 by omega)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have hp := zpow_right_strictMono₀ one_lt_phi h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem ratio_errors {x : ℝ} {n : ℤ} (a b : ℝ)
    (h : a < relativeError x n ∧ relativeError x n < b)
    (hu : ∀ m : ℤ, m ≠ n → relativeError x n < relativeError x m)
    {scale : ℝ} (hs : scale ≠ 0) (p q : ℤ) :
    a < |massOnRung scale p / massOnRung scale q - x| / x := by
  rw [ratio_of_assignments hs]
  change a < relativeError x (p - q)
  by_cases he : p - q = n
  · exact he.symm ▸ h.1
  · exact h.1.trans (hu _ he)

theorem high_powers :
    phi ^ (15 : ℤ) < 1364.001 ∧
    2206.99954 < phi ^ (16 : ℤ) ∧ phi ^ (16 : ℤ) < 2206.99955 := by
  obtain ⟨hl, hu⟩ := phi_bracket_tight
  change phi ^ (15 : ℕ) < _ ∧ _ < phi ^ (16 : ℕ) ∧ phi ^ (16 : ℕ) < _
  exact ⟨lt_of_le_of_lt (pow_le_pow_left₀ phi_pos.le hu.le _) (by norm_num),
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hl.le _),
    lt_of_le_of_lt (pow_le_pow_left₀ phi_pos.le hu.le _) (by norm_num)⟩

theorem low_powers :
    phi ^ (-12 : ℤ) < 0.003106 ∧
    0.00502499873 < phi ^ (-11 : ℤ) ∧ phi ^ (-11 : ℤ) < 0.00502499875 := by
  obtain ⟨hl, hu⟩ := phi_inv_bracket_tight
  rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow]
  change phi⁻¹ ^ (12 : ℕ) < _ ∧ _ < phi⁻¹ ^ (11 : ℕ) ∧ phi⁻¹ ^ (11 : ℕ) < _
  have hp := (inv_pos.mpr phi_pos).le
  exact ⟨lt_of_le_of_lt (pow_le_pow_left₀ hp hu.le _) (by norm_num),
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hl.le _),
    lt_of_le_of_lt (pow_le_pow_left₀ hp hu.le _) (by norm_num)⟩

theorem proton_electron_best {x : ℝ}
    (hx : within3Sigma x proton_electron_ratio_CODATA proton_electron_ratio_uncertainty) :
    (0.2019695 < relativeError x 16 ∧ relativeError x 16 < 0.2019696) ∧
      ∀ m : ℤ, m ≠ 16 → relativeError x 16 < relativeError x m := by
  unfold within3Sigma withinSigma proton_electron_ratio_CODATA proton_electron_ratio_uncertainty at hx
  rw [abs_le] at hx
  obtain ⟨h15, hl, hu⟩ := high_powers
  have hp : 0 < x := by linarith
  have hs : x < phi ^ (16 : ℤ) := by linarith
  refine ⟨?_, nearest_upper hp ?_ hs⟩
  · unfold relativeError
    rw [abs_of_pos (sub_pos.mpr hs), lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith
  · change phi ^ (15 : ℤ) + phi ^ (16 : ℤ) < 2 * x
    linarith

theorem electron_muon_best {x : ℝ}
    (hx : within3Sigma x electron_muon_ratio_CODATA electron_muon_ratio_uncertainty) :
    (0.0390102 < relativeError x (-11) ∧ relativeError x (-11) < 0.0390105) ∧
      ∀ m : ℤ, m ≠ -11 → relativeError x (-11) < relativeError x m := by
  unfold within3Sigma withinSigma electron_muon_ratio_CODATA electron_muon_ratio_uncertainty at hx
  rw [abs_le] at hx
  obtain ⟨h12, hl, hu⟩ := low_powers
  have hp : 0 < x := by linarith
  have hs : x < phi ^ (-11 : ℤ) := by linarith
  refine ⟨?_, nearest_upper hp ?_ hs⟩
  · unfold relativeError
    rw [abs_of_pos (sub_pos.mpr hs), lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith
  · change phi ^ (-12 : ℤ) + phi ^ (-11 : ℤ) < 2 * x
    linarith

theorem no_common_ladder {scale : ℝ} (hs : scale ≠ 0) (p e m : ℤ) :
    ¬ within3Sigma (massOnRung scale p / massOnRung scale e)
      proton_electron_ratio_CODATA proton_electron_ratio_uncertainty ∧
    ¬ within3Sigma (massOnRung scale e / massOnRung scale m)
      electron_muon_ratio_CODATA electron_muon_ratio_uncertainty := by
  constructor
  · intro h
    obtain ⟨hb, hu⟩ := proton_electron_best h
    have hf := ratio_errors _ _ hb hu hs p e
    norm_num at hf
  · intro h
    obtain ⟨hb, hu⟩ := electron_muon_best h
    have hf := ratio_errors _ _ hb hu hs e m
    norm_num at hf

end

end RecognitionPhysics.Derivation.Constants.MassLadderResiduals
