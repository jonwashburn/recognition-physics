import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation.Constants.ElectronRung
noncomputable section

def massOnRung (scale : ℝ) (r : ℤ) : ℝ := scale * phi ^ r

theorem massOnRung_pos {scale : ℝ} (h : 0 < scale) (r : ℤ) :
    0 < massOnRung scale r := mul_pos h (zpow_pos phi_pos _)

def electronAssignment : ℝ := massOnRung E_coh 2

theorem electronAssignment_spec :
    0 < electronAssignment ∧ electronAssignment = E_coh * phi ^ (2 : ℤ) :=
  ⟨massOnRung_pos E_coh_pos 2, rfl⟩

end
end RecognitionPhysics.Derivation.Constants.ElectronRung
