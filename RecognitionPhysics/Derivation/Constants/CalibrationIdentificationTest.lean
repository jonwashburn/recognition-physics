import RecognitionPhysics.Derivation.Constants.CalibrationEndpoints

/-! A finite positive table identifies both free parameters precisely when it
is feasible and both projected intervals collapse to points. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

open AnchorIndependence CalibrationIdentification

theorem identified_iff {ι : Type*} [Finite ι] (X : ι → Reading) :
    (∃! a, ∀ i, passes (X i) a) ↔
    consistent (timeBounds X) ∧ touching (timeBounds X) ∧ touching (energyBounds X) := by
  constructor
  · rintro ⟨a, ha, hu⟩
    refine ⟨(feasibility_iff X).mp ⟨a, ha⟩, ?_, ?_⟩
    · have h : ∃! s, ∀ j, (timeBounds X j).holds s := by
        refine ⟨_, (time_range X _).mp ⟨a, ha, rfl⟩, ?_⟩
        intro t ht
        obtain ⟨b, hb, rfl⟩ := (time_range X t).mpr ht
        rw [hu b hb]
      exact ((bounds_unique_iff _).mp h).2
    · have h : ∃! t, ∀ j, (energyBounds X j).holds t := by
        refine ⟨_, (energy_range X _).mp ⟨a, ha, rfl⟩, ?_⟩
        intro t ht
        obtain ⟨b, hb, rfl⟩ := (energy_range X t).mpr ht
        rw [hu b hb]
      exact ((bounds_unique_iff _).mp h).2
  · rintro ⟨hc, ht, he⟩
    obtain ⟨a, ha⟩ := (feasibility_iff X).mpr hc
    have htime := (bounds_unique_iff _).mpr ⟨hc, ht⟩
    have hao := (energy_range X _).mp ⟨a, ha, rfl⟩
    have henergy := (bounds_unique_iff _).mpr ⟨(bounds_iff _).mp ⟨_, hao⟩, he⟩
    refine ⟨a, ha, ?_⟩
    intro b hb
    apply calibration_ext
    · apply positive_log_eq b.seconds_pos a.seconds_pos
      exact htime.unique ((time_range X _).mp ⟨b, hb, rfl⟩) ((time_range X _).mp ⟨a, ha, rfl⟩)
    · apply positive_log_eq b.joules_pos a.joules_pos
      exact henergy.unique ((energy_range X _).mp ⟨b, hb, rfl⟩) hao

theorem finite_endpoint_test {ι : Type*} (X : ι → Reading) (s : Finset ι) :
    (∃ a, ∀ i ∈ s, passes (X i) a) ↔
    ∀ I ⊆ s, I.card ≤ 3 → consistent (timeBounds (fun i : I => X i)) := by
  rw [finite_iff]
  constructor
  · intro h I hI hc
    obtain ⟨a, ha⟩ := h I hI hc
    exact (feasibility_iff _).mp ⟨a, fun i => ha _ i.property⟩
  · intro h I hI hc
    obtain ⟨a, ha⟩ := (feasibility_iff _).mpr (h I hI hc)
    exact ⟨a, fun i hi => ha ⟨i, hi⟩⟩


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
