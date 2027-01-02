import RecognitionPhysics.Derivation.Constants.ScaleReconstruction
import RecognitionPhysics.Derivation.Constants.PlanckScaleMatching

/-!
# Two triples of Planck scales

Compare the three displayed native values with the scales reconstructed
from the native action, speed and gravitational coefficient. All three
unit multipliers may vary independently and must act on every entry.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.PlanckUnitAudit

open Dimensions CalibrationInvariants ScaleReconstruction

def root := Real.sqrt hbar

theorem root_pos : 0 < root := Real.sqrt_pos.mpr hbar_pos

theorem root_sq : root ^ 2 = hbar := Real.sq_sqrt hbar_pos.le

theorem root_lt_one : root < 1 := by
  rw [root, Real.sqrt_lt hbar_pos.le zero_le_one, one_pow]
  exact hbar_lt_one

theorem native_time : RSNativeUnits.planckTime_rs = Real.sqrt G := by
  simp [RSNativeUnits.planckTime_rs]

theorem native_length : RSNativeUnits.planckLength_rs = RSNativeUnits.planckTime_rs := by
  simp [RSNativeUnits.planckLength_rs]

theorem native_mass : RSNativeUnits.planckMass_rs = Real.sqrt (hbar / G) := by
  rw [RSNativeUnits.planckMass_rs, RSNativeUnits.hbarQuantum_eq_Ecoh, hbar_action_identity]
  simp [tau0]

theorem native_time_pos : 0 < RSNativeUnits.planckTime_rs := by
  rw [native_time]
  exact Real.sqrt_pos.mpr G_pos

theorem native_mass_pos : 0 < RSNativeUnits.planckMass_rs := by
  rw [native_mass]
  exact Real.sqrt_pos.mpr (div_pos hbar_pos G_pos)

theorem matching_length :
    PlanckScaleMatching.ell_P = root * RSNativeUnits.planckLength_rs := by
  rw [PlanckScaleMatching.ell_P, native_length, native_time, root, ← Real.sqrt_mul hbar_pos.le]
  simp [c]

/-- The unmodified triple has w = 1. Compare a common multiplier of the
two spacetime entries, leaving the designated mass unchanged. -/
def nativeTriple (w : ℝ) :=
  (w * RSNativeUnits.planckLength_rs, w * RSNativeUnits.planckTime_rs,
    RSNativeUnits.planckMass_rs)

theorem reconstructed :
    baseScales c hbar G = nativeTriple root := by
  rw [baseScales, nativeTriple, native_mass, native_length, native_time, root,
    ← Real.sqrt_mul hbar_pos.le]
  simp [c]

theorem native_iff (w : ℝ) : Matches c hbar G (nativeTriple w) ↔ w = root := by
  rw [matches_iff c_pos hbar_pos G_pos, reconstructed]
  constructor
  · intro h
    exact mul_right_cancel₀ native_time_pos.ne' (congrArg (fun s => s.2.1) h)
  · rintro rfl
    rfl

def converted (s : ℝ × ℝ × ℝ) (l t m : ℝ) := (s.1 * l, s.2.1 * t, s.2.2 * m)

theorem scale_mul (d : Dimension) (x y z l t m : ℝ) :
    scale d (x * l) (y * t) (z * m) = scale d x y z * scale d l t m := by
  rw [scale, scale, scale, mul_zpow, mul_zpow, mul_zpow]
  ring

/-- Matching is invariant under a coherent change of units, even when
the length, time and mass multipliers vary independently. -/
theorem convert_iff (s : ℝ × ℝ × ℝ) (c₁ h g : ℝ)
    {l t m : ℝ} (hl : 0 < l) (ht : 0 < t) (hm : 0 < m) :
    Matches (c₁ * scale dim_c l t m) (h * scale dim_hbar l t m) (g * scale dim_G l t m)
      (converted s l t m) ↔ Matches c₁ h g s := by
  obtain ⟨x,y,z⟩ := s
  have hp (d : Dimension) : scale d l t m ≠ 0 := by unfold scale; positivity
  simp only [converted, matches_dimensions, mul_pos_iff_of_pos_right hl,
    mul_pos_iff_of_pos_right ht, mul_pos_iff_of_pos_right hm, scale_mul,
    mul_left_inj' (hp dim_c), mul_left_inj' (hp dim_hbar), mul_left_inj' (hp dim_G)]

theorem free_units_iff (w : ℝ) {l t m : ℝ} (hl : 0 < l) (ht : 0 < t) (hm : 0 < m) :
    Matches (c * scale dim_c l t m) (hbar * scale dim_hbar l t m) (G * scale dim_G l t m)
      (converted (nativeTriple w) l t m) ↔ w = root := by
  rw [convert_iff _ _ _ _ hl ht hm, native_iff]

theorem no_unit_change {l t m : ℝ} (hl : 0 < l) (ht : 0 < t) (hm : 0 < m) :
    ¬ Matches (c * scale dim_c l t m) (hbar * scale dim_hbar l t m) (G * scale dim_G l t m)
      (converted (nativeTriple 1) l t m) := by
  rw [free_units_iff _ hl ht hm]
  exact root_lt_one.ne.symm

end RecognitionPhysics.Derivation.Constants.PlanckUnitAudit

end
