import RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates

/-!
# Exact projection of three independent anchor intervals onto the mass scale

The action, gravity and tick intervals are positive and closed. Lower bounds
larger than upper bounds are allowed in the projection and mean an empty set.
-/

namespace RecognitionPhysics.Derivation.Constants.AnchorMassRange

noncomputable section

open RSNativeUnits NativeScaleCompatibility MassCalibrationRatios JointCalibration AnchorMassCoordinates

variable (X Y T : Band)

def Anchors (a : ExternalCalibration) : Prop :=
  X.Accepts (actionRatio a) ∧ Y.Accepts (gravityRatio a) ∧ T.Accepts (tickRatio a)

def clockLow (r : ℝ) :=
  max (max (X.lo / r) (Y.lo * r)) (balancedRatio * T.lo)

def clockHigh (r : ℝ) :=
  min (min (X.hi / r) (Y.hi * r)) (balancedRatio * T.hi)

theorem clock_iff (a : ExternalCalibration) :
    Anchors X Y T a ↔ clockLow X Y T (shape a) ≤ clock a ∧
      clock a ≤ clockHigh X Y T (shape a) := by
  simp only [Anchors, Band.Accepts, clockLow, clockHigh, action_eq a, gravity_eq a,
    max_le_iff, le_min_iff, div_le_iff₀ (shape_pos a), le_div_iff₀ (shape_pos a)]
  unfold clock
  simp only [mul_le_mul_iff_right₀ balance_pos]
  tauto

theorem fiber_iff {r s : ℝ} (hr : 0 < r) :
    (∃! a : ExternalCalibration, Anchors X Y T a ∧ shape a = r ∧ clock a = s) ↔
    clockLow X Y T r ≤ s ∧ s ≤ clockHigh X Y T r := by
  constructor
  · rintro ⟨a, ⟨ha, rfl, rfl⟩, _⟩
    exact (clock_iff X Y T a).mp ha
  · intro h
    have hs : 0 < s := (mul_pos balance_pos T.pos).trans_le
      ((le_max_right _ _).trans h.1)
    obtain ⟨a, ⟨ha, hb⟩, hu⟩ := unique_coordinates hs hr
    refine ⟨a, ⟨?_, hb, ha⟩, fun b hv => hu b ⟨hv.2.2, hv.2.1⟩⟩
    rwa [clock_iff, ha, hb]

def low :=
  max (max (X.lo / (balancedRatio * T.hi)) (balancedRatio * T.lo / Y.hi))
    (Real.sqrt (X.lo / Y.hi))

def high :=
  min (min (X.hi / (balancedRatio * T.lo)) (balancedRatio * T.hi / Y.lo))
    (Real.sqrt (X.hi / Y.lo))

theorem low_pos : 0 < low X Y T :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos X.pos (Y.pos.trans_le Y.ordered))) (le_max_right _ _)

theorem order_iff {r : ℝ} (hr : 0 < r) :
    clockLow X Y T r ≤ clockHigh X Y T r ↔ low X Y T ≤ r ∧ r ≤ high X Y T := by
  have ht := mul_pos balance_pos T.pos
  have hT := mul_pos balance_pos (T.pos.trans_le T.ordered)
  have hy := Y.pos
  have hY := Y.pos.trans_le Y.ordered
  have e₁ : X.lo / r ≤ Y.hi * r ↔ Real.sqrt (X.lo / Y.hi) ≤ r := by
    rw [Real.sqrt_le_iff, and_iff_right hr.le, div_le_iff₀ hr, div_le_iff₀ hY, sq,
      mul_assoc, mul_comm Y.hi]
  have e₂ : Y.lo * r ≤ X.hi / r ↔ r ≤ Real.sqrt (X.hi / Y.lo) := by
    rw [Real.le_sqrt hr.le (div_pos (X.pos.trans_le X.ordered) hy).le,
      le_div_iff₀ hr, le_div_iff₀ hy, sq, mul_assoc, mul_comm Y.lo]
  have e₃ : X.lo / r ≤ balancedRatio * T.hi ↔ X.lo / (balancedRatio * T.hi) ≤ r := by
    rw [div_le_iff₀ hr, div_le_iff₀ hT, mul_comm r]
  have e₄ : Y.lo * r ≤ balancedRatio * T.hi ↔ r ≤ balancedRatio * T.hi / Y.lo := by
    rw [le_div_iff₀ hy, mul_comm r]
  have e₅ : balancedRatio * T.lo ≤ X.hi / r ↔ r ≤ X.hi / (balancedRatio * T.lo) := by
    rw [le_div_iff₀ hr, le_div_iff₀ ht, mul_comm r]
  have e₆ : balancedRatio * T.lo ≤ Y.hi * r ↔ balancedRatio * T.lo / Y.hi ≤ r := by
    rw [div_le_iff₀ hY, mul_comm r]
  have ha := div_le_div_of_nonneg_right X.ordered hr.le
  have hb := mul_le_mul_of_nonneg_right Y.ordered hr.le
  have hc := mul_le_mul_of_nonneg_left T.ordered balance_pos.le
  simp only [clockLow, clockHigh, low, high, max_le_iff, le_min_iff, ha, hb, hc,
    e₁, e₂, e₃, e₄, e₅, e₆, true_and, and_true]
  tauto

theorem shape_iff (r : ℝ) :
    (∃ a, Anchors X Y T a ∧ shape a = r) ↔ low X Y T ≤ r ∧ r ≤ high X Y T := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hl, hu⟩ := (clock_iff X Y T a).mp ha
    exact (order_iff X Y T (shape_pos a)).mp (hl.trans hu)
  · intro h
    have hr := (low_pos X Y T).trans_le h.1
    have hle := (order_iff X Y T hr).mpr h
    obtain ⟨a, ⟨ha, he, _⟩, _⟩ := (fiber_iff X Y T hr).mpr ⟨le_rfl, hle⟩
    exact ⟨a, ha, he⟩

def lower := unitScale * low X Y T

def upper := unitScale * high X Y T

theorem lower_pos : 0 < lower X Y T := mul_pos unit_pos (low_pos X Y T)

theorem projection (z : ℝ) :
    (∃ a, Anchors X Y T a ∧ origin a = z) ↔ lower X Y T ≤ z ∧ z ≤ upper X Y T := by
  have h (a : ExternalCalibration) : origin a = z ↔ shape a = z / unitScale := by
    rw [origin_eq, eq_div_iff (ne_of_gt unit_pos), mul_comm (shape a)]
  simp only [h, shape_iff, le_div_iff₀ unit_pos, div_le_iff₀ unit_pos, lower, upper,
    mul_comm (low X Y T), mul_comm (high X Y T)]

end
end RecognitionPhysics.Derivation.Constants.AnchorMassRange
