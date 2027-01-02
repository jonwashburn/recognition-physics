import RecognitionPhysics.Derivation.Constants.MassTriplet

namespace RecognitionPhysics.Derivation.Constants.MassScaleOptimum

noncomputable section

open MassShape MassTriplet ElectronRung ExternalAnchors

/-- Three individual mass targets expressed using the same electron mass and two ratios. -/
def MassFit (scale : ℝ) (e p m : ℤ) (t : ℝ) : Prop :=
  Band t (massOnRung scale e / electron_mass_kg) ∧
  Band t (massOnRung scale p / (electron_mass_kg * proton_electron_ratio_CODATA)) ∧
  Band t (massOnRung scale m / (electron_mass_kg / electron_muon_ratio_CODATA))

theorem electron_pos : 0 < electron_mass_kg := by norm_num [electron_mass_kg]

theorem rebase (scale : ℝ) (e p m : ℤ) (t : ℝ) :
    MassFit scale e p m t ↔
      Fit (massOnRung scale e / electron_mass_kg) (p - e - 16) (m - e - 11) t := by
  have hpow (r k : ℤ) : phi ^ r = phi ^ e * phi ^ k * phi ^ (r - e - k) := by
    rw [← zpow_add₀ phi_ne_zero, ← zpow_add₀ phi_ne_zero,
      show e + k + (r - e - k) = r by omega]
  have hp : 0 < proton_electron_ratio_CODATA := by norm_num [proton_electron_ratio_CODATA]
  have hm : 0 < electron_muon_ratio_CODATA := by norm_num [electron_muon_ratio_CODATA]
  have he := electron_pos
  unfold MassFit Fit massOnRung protonFactor muonFactor
  rw [hpow p 16, hpow m 11]
  have pe : scale * (phi ^ e * phi ^ (16 : ℤ) * phi ^ (p - e - 16)) /
      (electron_mass_kg * proton_electron_ratio_CODATA) =
      scale * phi ^ e / electron_mass_kg * (phi ^ (16 : ℤ) /
      proton_electron_ratio_CODATA) * phi ^ (p - e - 16) := by field_simp
  have me : scale * (phi ^ e * phi ^ (11 : ℤ) * phi ^ (m - e - 11)) /
      (electron_mass_kg / electron_muon_ratio_CODATA) =
      scale * phi ^ e / electron_mass_kg * (phi ^ (11 : ℤ) *
      electron_muon_ratio_CODATA) * phi ^ (m - e - 11) := by field_simp
  rw [pe, me]

theorem optimal_iff (scale : ℝ) (e p m : ℤ) :
    MassFit scale e p m floorError ↔
    massOnRung scale e = balance * electron_mass_kg ∧ p = e + 16 ∧ m = e + 11 := by
  rw [rebase]
  constructor
  · intro h
    obtain ⟨_, hz, hi, hj⟩ := rigidity h le_rfl
    exact ⟨(div_eq_iff electron_pos.ne.symm).mp hz, by omega, by omega⟩
  · rintro ⟨hz, rfl, rfl⟩
    rw [(div_eq_iff electron_pos.ne.symm).mpr hz, show e + 16 - e - 16 = 0 by omega,
      show e + 11 - e - 11 = 0 by omega]
    exact attain le_rfl

theorem free_iff (e : ℤ) (t : ℝ) :
    (∃ (scale : ℝ) (p m : ℤ), 0 < scale ∧ MassFit scale e p m t) ↔ floorError ≤ t := by
  constructor
  · rintro ⟨s, p, m, _, h⟩
    exact lower ((rebase s e p m t).mp h)
  · intro ht
    have hp := zpow_pos phi_pos e
    refine ⟨balance * electron_mass_kg / phi ^ e, e + 16, e + 11,
      div_pos (mul_pos (by linarith [numeric.1.1]) electron_pos) hp, ?_⟩
    rw [rebase, massOnRung, div_mul_cancel₀ _ hp.ne.symm,
      mul_div_cancel_right₀ _ electron_pos.ne.symm, show e + 16 - e - 16 = 0 by omega,
      show e + 11 - e - 11 = 0 by omega]
    exact attain ht

end

end RecognitionPhysics.Derivation.Constants.MassScaleOptimum
