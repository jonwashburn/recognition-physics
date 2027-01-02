import RecognitionPhysics.Derivation.Constants.FiniteLinearBounds

/-! Project two-dimensional inequalities onto a coordinate. Each row parallel
to the eliminated axis gives a bound, as does each lower and upper pair.
Inapplicable comparisons reduce to 0 ≤ 0. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

structure PlaneBound where
  x : ℝ
  y : ℝ
  rhs : ℝ

def PlaneBound.atFirst (H : PlaneBound) (s : ℝ) : Bound := ⟨H.y, H.rhs - H.x * s⟩

def PlaneBound.swap (H : PlaneBound) : PlaneBound := ⟨H.y, H.x, H.rhs⟩

def project {ι : Type*} (H : ι → PlaneBound) : ι ⊕ (ι × ι) → Bound
  | .inl i =>
      if (H i).y = 0 then ⟨(H i).x, (H i).rhs⟩ else ⟨0, 0⟩
  | .inr (i, j) =>
      if (H i).y < 0 ∧ 0 < (H j).y then
        ⟨(H j).x / (H j).y - (H i).x / (H i).y,
         (H j).rhs / (H j).y - (H i).rhs / (H i).y⟩
      else ⟨0, 0⟩

theorem direct_iff {ι : Type*} (H : ι → PlaneBound) (i : ι) (s : ℝ) :
    (project H (.inl i)).holds s ↔
    ((H i).y = 0 → 0 ≤ ((H i).atFirst s).rhs) := by
  by_cases h : (H i).y = 0
  · simp only [project, if_true, Bound.holds, PlaneBound.atFirst, sub_nonneg, h, true_implies]
  · simp [project, h, Bound.holds]

theorem paired_iff {ι : Type*} (H : ι → PlaneBound) (i j : ι) (s : ℝ) :
    (project H (.inr (i, j))).holds s ↔
    ((H i).y < 0 → 0 < (H j).y → ((H i).atFirst s).edge ≤ ((H j).atFirst s).edge) := by
  rw [← and_imp]
  by_cases h : (H i).y < 0 ∧ 0 < (H j).y
  · rw [project, if_pos h, imp_iff_right h]
    simp only [Bound.holds, Bound.edge, PlaneBound.atFirst, sub_mul, sub_div, mul_div_right_comm]
    constructor <;> intro hle <;> linarith
  · simp only [project, if_false, Bound.holds, zero_mul, le_refl, false_implies, h]

theorem projection_iff {ι : Type*} [Finite ι] (H : ι → PlaneBound) (s : ℝ) :
    (∃ t, ∀ i, (H i).x * s + (H i).y * t ≤ (H i).rhs) ↔
    ∀ j, (project H j).holds s := by
  have h (t : ℝ) (i : ι) :
      (H i).x * s + (H i).y * t ≤ (H i).rhs ↔ ((H i).atFirst s).holds t := by
    simp only [Bound.holds, PlaneBound.atFirst, le_sub_iff_add_le, add_comm]
  simp_rw [h]
  rw [bounds_iff (fun i => (H i).atFirst s)]
  constructor
  · rintro ⟨hf, hp⟩ (i | ⟨i, j⟩)
    · exact (direct_iff H i s).mpr (hf i)
    · exact (paired_iff H i j s).mpr (hp i j)
  · intro ht
    exact ⟨fun i => (direct_iff H i s).mp (ht _),
      fun i j => (paired_iff H i j s).mp (ht _)⟩

theorem plane_iff {ι : Type*} [Finite ι] (H : ι → PlaneBound) :
    (∃ s t, ∀ i, (H i).x * s + (H i).y * t ≤ (H i).rhs) ↔ consistent (project H) := by
  simp_rw [projection_iff]
  exact bounds_iff _


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
