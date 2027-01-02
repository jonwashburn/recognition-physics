import RecognitionPhysics.Derivation.Constants.MassTargetCeiling

namespace RecognitionPhysics.Derivation.Constants.MassAssignment

noncomputable section

open MassShape MassScaleOptimum MassCalibrationRatios MassCalibrationIdentity MassAnchorCost
open ElectronRung ElectronGravityInvariant ElectronScaleTest ExternalAnchors RSNativeUnits

/-- Native to nominal coupling ratio using the literal electronAssignment. -/
def fixedRatio := coupling G electronAssignment hbar 1 /
  coupling G_SI electron_mass_kg hbar_SI c_SI

theorem ratio_bounds : 1.41e45 < fixedRatio ∧ fixedRatio < 1.42e45 := by
  have hp : 0 < coupling G_SI electron_mass_kg hbar_SI c_SI := by
    norm_num [coupling, G_SI, electron_mass_kg, hbar_SI, c_SI]
  rw [fixedRatio, lt_div_iff₀ hp, div_lt_iff₀ hp]
  obtain ⟨hl, hu⟩ := native_interval
  unfold coupling G_SI electron_mass_kg hbar_SI c_SI
  unfold coupling at hl hu
  constructor <;> linarith

theorem fixed_pos : 0 < fixedRatio := by linarith [ratio_bounds.1]

theorem ratio_change : fixedRatio = couplingRatio * (phi ^ (108 : ℤ)) ^ 2 := by
  have he : electronAssignment = massOnRung E_coh (-106) * phi ^ (108 : ℤ) := by
    rw [electronAssignment, massOnRung, massOnRung, mul_assoc, ← zpow_add₀ phi_ne_zero,
      show (-106 : ℤ) + 108 = 2 by norm_num]
  rw [fixedRatio, couplingRatio, he, ElectronRungExclusion.rungCoupling]
  unfold coupling
  ring

theorem coordinate (a : ExternalCalibration) :
    electronRatio a = origin a * phi ^ (108 : ℤ) := coord a 2

theorem assigned_fit (a : ExternalCalibration) (p m : ℤ) (t : ℝ) :
    CalibratedFit a 2 p m t ↔ MassTriplet.Fit (electronRatio a) (p - 2 - 16) (m - 2 - 11) t := by
  rw [as_free, rebase, ← as_scale]
  rfl

theorem ratio_deviation (z : ℝ) :
    deviation (z / phi ^ (108 : ℤ)) = (fixedRatio - z ^ 2) / (fixedRatio + z ^ 2) := by
  have hp := zpow_pos phi_pos (108 : ℤ)
  rw [deviation, ratio_change, div_pow, ← mul_div_mul_right _ _ (pow_ne_zero 2 hp.ne.symm),
    sub_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne.symm)]

theorem exact_feasibility {z : ℝ} (hz : 0 < z) (d : ℝ) :
    (∃ a : ExternalCalibration, Budget a d ∧ electronRatio a = z) ↔
      |fixedRatio - z ^ 2| ≤ d * (fixedRatio + z ^ 2) := by
  have hp := zpow_pos phi_pos (108 : ℤ)
  have hq : 0 < fixedRatio + z ^ 2 := by linarith [fixed_pos, sq_nonneg z]
  simp only [coordinate, ← eq_div_iff hp.ne.symm, feasible_iff (div_pos hz hp),
    ratio_deviation, abs_div, abs_of_pos hq, div_le_iff₀ hq]

end

end RecognitionPhysics.Derivation.Constants.MassAssignment
