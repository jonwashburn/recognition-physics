import RecognitionPhysics.Derivation.Constants.MassCalibrationRatios

namespace RecognitionPhysics.Derivation.Constants.MassCalibrationIdentity

noncomputable section

open MassShape MassScaleOptimum MassCalibrationRatios Derivation ElectronRung ExternalAnchors
open ElectronGravityInvariant ElectronRungExclusion NativeScaleCompatibility NormalizationCalibration

/-- Native coupling at the coordinate origin divided by the public nominal coupling. -/
def couplingRatio : ℝ :=
  rungCoupling (-106) / coupling G_SI electron_mass_kg hbar_SI c_SI

theorem ratio_bounds : 1.019117 < couplingRatio ∧ couplingRatio < 1.019232 := by
  have hp : 0 < coupling G_SI electron_mass_kg hbar_SI c_SI := by
    norm_num [coupling, G_SI, electron_mass_kg, hbar_SI, c_SI]
  rw [couplingRatio, lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold coupling G_SI electron_mass_kg hbar_SI c_SI
  obtain ⟨hl, hu⟩ := adjacent_intervals.2
  constructor <;> linarith

theorem ratio_pos : 0 < couplingRatio := by linarith [ratio_bounds.1]

theorem identity (a : RSNativeUnits.ExternalCalibration) :
    origin a ^ 2 * gravityRatio a = couplingRatio * actionRatio a := by
  have hh := hbar_pos
  have ha : 0 < action a := CalibrationInvariants.factor_pos _ _
  have he := electron_pos
  have ht := hbar_codata_pos
  have hg := G_codata_pos
  have hc := c_codata_pos
  rw [couplingRatio, rungCoupling, ← calibration_cancels a, origin, kg, coupling, coupling,
    show c_SI = c_codata from rfl, show G_SI = G_codata from rfl,
    show hbar_SI = hbar_codata from rfl, gravityRatio, actionRatio]
  field_simp

end

end RecognitionPhysics.Derivation.Constants.MassCalibrationIdentity
