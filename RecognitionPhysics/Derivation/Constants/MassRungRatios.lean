import RecognitionPhysics.Derivation.Constants.ElectronRung

namespace RecognitionPhysics.Derivation.Constants.MassRungRatios
open ElectronRung

theorem ratio_of_assignments {scale : ℝ} (hs : scale ≠ 0) (p q : ℤ) :
    massOnRung scale p / massOnRung scale q = phi ^ (p - q) := by
  unfold massOnRung
  rw [mul_div_mul_left _ _ hs, zpow_sub₀ phi_ne_zero]

theorem proton_electron_ratio_from_ladder (r_p : ℤ) (m_p : ℝ)
    (hm_p : m_p = massOnRung E_coh r_p) :
    m_p / electronAssignment = phi ^ (r_p - 2) := by
  rw [hm_p, electronAssignment]
  exact ratio_of_assignments E_coh_pos.ne' r_p 2

end RecognitionPhysics.Derivation.Constants.MassRungRatios
