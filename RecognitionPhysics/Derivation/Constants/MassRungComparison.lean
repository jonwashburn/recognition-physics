import RecognitionPhysics.Derivation.Constants.MassRungRatios

namespace RecognitionPhysics.Derivation.Constants.MassRungComparison
open ElectronRung MassRungRatios
noncomputable section

def suppliedRatio : ℝ := 246000 / 0.511

theorem suppliedRatio_range : (300000 : ℝ) < suppliedRatio ∧ suppliedRatio < 600000 := by
  norm_num [suppliedRatio]

theorem suppliedRatio_between_powers :
    phi ^ (27 : ℤ) < suppliedRatio ∧ suppliedRatio < phi ^ (28 : ℤ) := by
  have h27 : phi ^ (27 : ℕ) ≤ (1.62 : ℝ) ^ (27 : ℕ) :=
    pow_le_pow_left₀ phi_pos.le phi_lt_onePointSixTwo.le _
  have h28 : (1.61 : ℝ) ^ (28 : ℕ) ≤ phi ^ (28 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) phi_gt_onePointSixOne.le _
  change phi ^ (27 : ℕ) < suppliedRatio ∧ suppliedRatio < phi ^ (28 : ℕ)
  exact ⟨lt_of_le_of_lt h27 (by norm_num [suppliedRatio]),
    lt_of_lt_of_le (by norm_num [suppliedRatio]) h28⟩

theorem suppliedRatio_ne_zpow (r : ℤ) : suppliedRatio ≠ phi ^ r := by
  have h := suppliedRatio_between_powers
  rcases le_or_gt r 27 with hr | hr
  · exact ne_of_gt (lt_of_le_of_lt (zpow_le_zpow_right₀ one_lt_phi.le hr) h.1)
  · have h28 : (28 : ℤ) ≤ r := by omega
    exact ne_of_lt (lt_of_lt_of_le h.2 (zpow_le_zpow_right₀ one_lt_phi.le h28))

theorem suppliedRatio_ne_ladder_ratio {scale : ℝ} (hs : scale ≠ 0) (p q : ℤ) :
    suppliedRatio ≠ massOnRung scale p / massOnRung scale q := by
  rw [ratio_of_assignments hs]
  exact suppliedRatio_ne_zpow _

end
end RecognitionPhysics.Derivation.Constants.MassRungComparison
