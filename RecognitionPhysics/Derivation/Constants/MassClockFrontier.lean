import RecognitionPhysics.Derivation.Constants.JointMassTest
import RecognitionPhysics.Derivation.Constants.MassFrontier

/-!
# Sharp three-mass frontier with an independent tick interval

The action and gravity ratios lie in the same positive interval X. The tick
ratio lies in T. Exchanging action and gravity inverts the shape. This makes
the exact projected interval reciprocal and reduces the problem to the
published symmetric-budget frontier with a computable effective budget.
-/

namespace RecognitionPhysics.Derivation.Constants.MassClockFrontier

noncomputable section

open RSNativeUnits NativeScaleCompatibility MassCalibrationRatios AnchorMassCoordinates AnchorMassRange MassAnchorCost MassCalibrationIdentity JointMassTest

variable (X T : JointCalibration.Band)

theorem reciprocal {r : ℝ} (hr : 0 < r) :
    r ≤ high X X T ↔ low X X T ≤ 1 / r := by
  have hm := X.pos.trans_le X.ordered
  have hl := mul_pos JointCalibration.balance_pos T.pos
  have hu := mul_pos JointCalibration.balance_pos (T.pos.trans_le T.ordered)
  have e₁ : r ≤ X.hi / (balancedRatio * T.lo) ↔ balancedRatio * T.lo / X.hi ≤ 1 / r := by
    rw [le_div_iff₀ hl, div_le_div_iff₀ hm hr, one_mul, mul_comm r]
  have e₂ : r ≤ balancedRatio * T.hi / X.lo ↔ X.lo / (balancedRatio * T.hi) ≤ 1 / r := by
    rw [le_div_iff₀ X.pos, div_le_div_iff₀ hu hr, one_mul, mul_comm r]
  have e₃ : r ≤ Real.sqrt (X.hi / X.lo) ↔ Real.sqrt (X.lo / X.hi) ≤ 1 / r := by
    rw [Real.le_sqrt hr.le (div_pos hm X.pos).le, Real.sqrt_le_iff,
      and_iff_right (div_pos one_pos hr).le, div_pow, one_pow, le_div_iff₀ X.pos,
      div_le_div_iff₀ hm (sq_pos_of_pos hr), one_mul, mul_comm X.lo]
  rw [high, low, le_min_iff, le_min_iff, max_le_iff, max_le_iff, e₁, e₂, e₃]
  tauto

def cost (r : ℝ) := (1 - r ^ 2) / (1 + r ^ 2)

theorem cost_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    cost x ≤ cost y ↔ y ≤ x := by
  rw [cost, cost, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! hlt
    nlinarith
  · intro h
    nlinarith

theorem cost_inv {r : ℝ} (hr : 0 < r) : cost (1 / r) = -cost r := by
  rw [cost, cost, div_pow, one_pow]
  field_simp
  ring

theorem mass_cost (a : ExternalCalibration) : deviation (origin a) = cost (shape a) := by
  rw [deviation, origin_eq, mul_pow, unitScale, Real.sq_sqrt ratio_pos.le, cost]
  have hp := ratio_pos
  rw [← mul_one couplingRatio]
  field_simp

def effective := cost (low X X T)

theorem same_origin (a : ExternalCalibration) :
    (∃ b, Anchors X X T b ∧ origin b = origin a) ↔
      |deviation (origin a)| ≤ effective X T := by
  have same (b : ExternalCalibration) : origin b = origin a ↔ shape b = shape a := by
    rw [origin_eq, origin_eq]
    exact ⟨mul_left_cancel₀ (ne_of_gt unit_pos), fun he => by rw [he]⟩
  have hp := shape_pos a
  have hl := low_pos X X T
  simp only [same, shape_iff, reciprocal X T hp, mass_cost, effective]
  rw [abs_le, neg_le, ← cost_inv hp, cost_order (div_pos one_pos hp) hl, cost_order hp hl,
    and_comm]

theorem fixed_reduction (e p m : ℤ) (t : ℝ) :
    (∃ a, Anchors X X T a ∧ CalibratedFit a e p m t) ↔
    ∃ b, Budget b (effective X T) ∧ CalibratedFit b e p m t := by
  have transfer (a b : ExternalCalibration) (he : origin b = origin a) :
      CalibratedFit a e p m t → CalibratedFit b e p m t := by
    rw [coordinates, coordinates, he]
    exact id
  constructor
  · rintro ⟨a,ha,hf⟩
    have h := (same_origin X T a).mp ⟨a,ha,rfl⟩
    obtain ⟨b,hb,he⟩ := (feasible_iff (origin_pos a) _).mpr h
    exact ⟨b,hb,transfer a b he hf⟩
  · rintro ⟨a,ha,hf⟩
    obtain ⟨b,hb,he⟩ := (same_origin X T a).mpr (necessary ha)
    exact ⟨b,hb,transfer a b he hf⟩

theorem reduction (t : ℝ) :
    Joint X X T t ↔ MassFrontier.Achievable (effective X T) t := by
  constructor
  · rintro ⟨a, e, p, m, ha, hf⟩
    obtain ⟨b,hb,hg⟩ := (fixed_reduction X T e p m t).mp ⟨a,ha,hf⟩
    exact ⟨b,e,p,m,hb,hg⟩
  · rintro ⟨a, e, p, m, ha, hf⟩
    obtain ⟨b,hb,hg⟩ := (fixed_reduction X T e p m t).mpr ⟨a,ha,hf⟩
    exact ⟨b,e,p,m,hb,hg⟩

/-- A negative effective budget means the anchors themselves are incompatible.
Otherwise the least admissible error is attained. -/
theorem optimum_iff (t : ℝ) :
    Joint X X T t ↔ 0 ≤ effective X T ∧ MassFrontier.optimum (effective X T) ≤ t :=
  (reduction X T t).trans (MassFrontier.achievable_iff _ t)

theorem floor_iff : Joint X X T MassShape.floorError ↔ MassBudget.threshold ≤ effective X T :=
  (reduction X T _).trans (MassFrontier.floor_iff _)

end
end RecognitionPhysics.Derivation.Constants.MassClockFrontier
