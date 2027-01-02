import RecognitionPhysics.Derivation.Constants.SharedAnchorIntervals
import RecognitionPhysics.Derivation.Constants.MassCalibrationIdentity

/-!
# Two coordinates for one calibration

The normalized tick is the positive square root of the product of the action
and gravity ratios. The mass coordinate divided by its value at equal anchors
is the positive square root of their quotient.
-/

namespace RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates

noncomputable section

open RSNativeUnits NativeScaleCompatibility MassCalibrationRatios JointCalibration MassCalibrationIdentity

def unitScale : ℝ := Real.sqrt couplingRatio

theorem unit_pos : 0 < unitScale := Real.sqrt_pos.mpr ratio_pos

def clock (a : ExternalCalibration) := balancedRatio * tickRatio a

def shape (a : ExternalCalibration) := actionRatio a / clock a

variable (a : ExternalCalibration)

theorem clock_pos : 0 < clock a := mul_pos balance_pos (tick_pos a)

theorem shape_pos : 0 < shape a := div_pos (action_pos a) (clock_pos a)

theorem action_eq : actionRatio a = clock a * shape a := by
  rw [shape, mul_div_cancel₀ _ (ne_of_gt (clock_pos a))]

theorem gravity_eq : gravityRatio a = clock a / shape a := by
  have hp : actionRatio a * gravityRatio a = clock a ^ 2 := product a
  rw [action_eq, mul_assoc, sq] at hp
  rw [eq_div_iff (ne_of_gt (shape_pos a)), mul_comm]
  exact mul_left_cancel₀ (ne_of_gt (clock_pos a)) hp

theorem origin_eq : origin a = unitScale * shape a := by
  have h := MassCalibrationIdentity.identity a
  rw [gravity_eq, action_eq] at h
  apply (sq_eq_sq₀ (origin_pos a).le (mul_pos unit_pos (shape_pos a)).le).mp
  rw [mul_pow, unitScale, Real.sq_sqrt ratio_pos.le]
  have hh := ne_of_gt (shape_pos a)
  have hc := ne_of_gt (clock_pos a)
  field_simp at h
  rw [h, mul_comm (shape a ^ 2)]

/-- Every positive clock and shape pair is realized by a unique calibration. -/
theorem unique_coordinates {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∃! b : ExternalCalibration, clock b = s ∧ shape b = r := by
  obtain ⟨b, ⟨hb, hg⟩, hu⟩ := unique_pair (mul_pos hs hr) (div_pos hs hr)
  have he : clock b = s := by
    apply (sq_eq_sq₀ (clock_pos b).le hs.le).mp
    rw [clock, ← product, hb, hg]
    field_simp
  refine ⟨b, ⟨he, ?_⟩, ?_⟩
  · rw [shape, he, hb, mul_div_cancel_left₀ _ (ne_of_gt hs)]
  · rintro c ⟨hcs, hcr⟩
    exact hu c ⟨by rw [action_eq, hcs, hcr], by rw [gravity_eq, hcs, hcr]⟩

theorem unique_mass_tick {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∃! b : ExternalCalibration, origin b = z ∧ tickRatio b = t := by
  have hc (b : ExternalCalibration) :
      origin b = z ∧ tickRatio b = t ↔
      clock b = balancedRatio * t ∧ shape b = z / unitScale := by
    rw [origin_eq, clock, eq_div_iff (ne_of_gt unit_pos), mul_comm (shape b)]
    constructor
    · exact fun h => ⟨by rw [h.2], h.1⟩
    · exact fun h => ⟨h.2, mul_left_cancel₀ (ne_of_gt balance_pos) h.1⟩
  simp only [ExistsUnique, hc]
  exact unique_coordinates (mul_pos balance_pos ht) (div_pos hz unit_pos)

end
end RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates
