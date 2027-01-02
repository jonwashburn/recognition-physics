import RecognitionPhysics.Derivation.Constants.IntervalProjection

/-! A finite endpoint test and the exact coordinate ranges, expressed in
the time and energy logarithms of the public calibration. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

open AnchorIndependence CalibrationIdentification

def planes {ι : Type*} (X : ι → Reading) : ι × Bool → PlaneBound
  | (i, true) => ⟨AnchorIndependence.slope (X i).dim, weight (X i).dim,
      Real.log (X i).band.hi - logRow (X i) (0, 0)⟩
  | (i, false) => ⟨-AnchorIndependence.slope (X i).dim, -weight (X i).dim,
      logRow (X i) (0, 0) - Real.log (X i).band.lo⟩

def timeBounds {ι : Type*} (X : ι → Reading) := project (planes X)

def energyBounds {ι : Type*} (X : ι → Reading) := project (fun i => (planes X i).swap)

theorem strip_iff {ι : Type*} (X : ι → Reading) (s t : ℝ) :
    (∀ i, (s, t) ∈ strip (X i)) ↔
    ∀ k, (planes X k).x * s + (planes X k).y * t ≤ (planes X k).rhs := by
  constructor
  · rintro h ⟨i, b⟩
    obtain ⟨hl, hu⟩ := h i
    cases b <;> simp only [planes, logRow, mul_zero] at * <;> linarith
  · intro h i
    have hl := h (i, false)
    have hu := h (i, true)
    constructor <;> simp only [planes, logRow, mul_zero] at * <;> linarith

theorem fits_iff {ι : Type*} (X : ι → Reading) (s t : ℝ) :
    (∃ a, (∀ i, passes (X i) a) ∧ logPoint a = (s, t)) ↔
    ∀ k, (planes X k).x * s + (planes X k).y * t ≤ (planes X k).rhs := by
  rw [← strip_iff]
  constructor
  · rintro ⟨a, ha, he⟩ i
    rw [← he]
    exact (passes_iff _ _).mp (ha i)
  · intro h
    have he : logPoint (logCalibration s t) = (s, t) := by
      simp [logPoint, logCalibration, calibrated]
    refine ⟨logCalibration s t, fun i => (passes_iff _ _).mpr ?_, he⟩
    rw [he]
    exact h i

theorem time_range {ι : Type*} [Finite ι] (X : ι → Reading) (s : ℝ) :
    (∃ a, (∀ i, passes (X i) a) ∧ Real.log a.seconds_per_tick = s) ↔
    ∀ j, (timeBounds X j).holds s := by
  rw [timeBounds, ← projection_iff]
  simp_rw [← fits_iff]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨_, a, h, rfl⟩
  · rintro ⟨t, a, h, he⟩
    exact ⟨a, h, congrArg Prod.fst he⟩

theorem energy_range {ι : Type*} [Finite ι] (X : ι → Reading) (t : ℝ) :
    (∃ a, (∀ i, passes (X i) a) ∧ Real.log a.joules_per_coh = t) ↔
    ∀ j, (energyBounds X j).holds t := by
  rw [energyBounds, ← projection_iff]
  simp only [PlaneBound.swap, add_comm ((planes X _).y * t)]
  simp_rw [← fits_iff]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨_, a, h, rfl⟩
  · rintro ⟨s, a, h, he⟩
    exact ⟨a, h, congrArg Prod.snd he⟩

theorem feasibility_iff {ι : Type*} [Finite ι] (X : ι → Reading) :
    (∃ a, ∀ i, passes (X i) a) ↔ consistent (timeBounds X) := by
  rw [← bounds_iff]
  simp_rw [← time_range]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨_, a, h, rfl⟩
  · rintro ⟨_, a, h, _⟩
    exact ⟨a, h⟩


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
