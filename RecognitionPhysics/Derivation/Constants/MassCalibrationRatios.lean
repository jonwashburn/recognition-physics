import RecognitionPhysics.Derivation.Constants.MassScaleOptimum
import RecognitionPhysics.Derivation.Constants.ElectronRungExclusion

namespace RecognitionPhysics.Derivation.Constants.MassCalibrationRatios

noncomputable section

open MassShape MassScaleOptimum ElectronRung ExternalAnchors NativeScaleCompatibility
open RSNativeUnits

/-- One speed-consistent calibration for every rung. -/
def kg (a : ExternalCalibration) (r : ℤ) : ℝ := to_kg a (massOnRung E_coh r)

/-- The electron rung used as a coordinate. Assignments may use any integer. -/
def origin (a : ExternalCalibration) := kg a (-106) / electron_mass_kg

def Budget (a : ExternalCalibration) (d : ℝ) : Prop :=
  Band d (actionRatio a) ∧ Band d (gravityRatio a)

def CalibratedFit (a : ExternalCalibration) (e p m : ℤ) (t : ℝ) : Prop :=
  Band t (kg a e / electron_mass_kg) ∧
  Band t (kg a p / (electron_mass_kg * proton_electron_ratio_CODATA)) ∧
  Band t (kg a m / (electron_mass_kg / electron_muon_ratio_CODATA))

theorem origin_pos (a : ExternalCalibration) : 0 < origin a := by
  unfold origin kg to_kg
  exact div_pos (div_pos (mul_pos (massOnRung_pos E_coh_pos _) a.joules_pos)
    (by norm_num)) electron_pos

theorem as_scale (a : ExternalCalibration) (r : ℤ) :
    kg a r = massOnRung (to_kg a E_coh) r := by
  unfold kg to_kg massOnRung
  ring

theorem as_free (a : ExternalCalibration) (e p m : ℤ) (t : ℝ) :
    CalibratedFit a e p m t ↔ MassFit (to_kg a E_coh) e p m t := by
  simp only [CalibratedFit, as_scale, MassFit]

theorem coord (a : ExternalCalibration) (e : ℤ) :
    kg a e / electron_mass_kg = origin a * phi ^ (e + 106) := by
  rw [origin, as_scale, as_scale, massOnRung, massOnRung]
  have h : phi ^ e = phi ^ (-106 : ℤ) * phi ^ (e + 106) := by
    rw [← zpow_add₀ phi_ne_zero, show -106 + (e + 106) = e by omega]
  rw [h]
  ring

theorem coordinates (a : ExternalCalibration) (e p m : ℤ) (t : ℝ) :
    CalibratedFit a e p m t ↔
      Band t (origin a * phi ^ (e + 106)) ∧
      Band t (origin a * protonFactor * phi ^ (p + 90)) ∧
      Band t (origin a * muonFactor * phi ^ (m + 95)) := by
  rw [as_free, rebase, ← as_scale, coord, MassTriplet.Fit]
  have h (c : ℝ) (k : ℤ) :
      origin a * phi ^ (e + 106) * c * phi ^ k =
        origin a * c * phi ^ (e + 106 + k) := by
    rw [zpow_add₀ phi_ne_zero (e + 106) k]
    ring
  rw [h, h, show e + 106 + (p - e - 16) = p + 90 by omega,
    show e + 106 + (m - e - 11) = m + 95 by omega]

theorem free_lower {a : ExternalCalibration} {e p m : ℤ} {t : ℝ}
    (h : CalibratedFit a e p m t) : floorError ≤ t :=
  MassTriplet.lower ((rebase _ e p m t).mp ((as_free _ _ _ _ _).mp h))

end

end RecognitionPhysics.Derivation.Constants.MassCalibrationRatios
