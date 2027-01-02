import RecognitionPhysics.Derivation.Constants.AnchorMassRange
import RecognitionPhysics.Derivation.Constants.MassScaleCandidates

/-!
# Three mass targets and three anchor intervals under one calibration

The integer assignments range over all of ℤ. The criterion uses exact real
operations and ceilings. It includes singleton anchor intervals, attained
endpoints, the empty projection and tolerances at or above one.
-/

namespace RecognitionPhysics.Derivation.Constants.JointMassTest

noncomputable section

open RSNativeUnits NativeScaleCompatibility MassCalibrationRatios AnchorMassRange MassScaleCandidates MassShape

variable (X Y T : JointCalibration.Band)

def Joint (t : ℝ) : Prop :=
  ∃ (a : ExternalCalibration) (e p m : ℤ), Anchors X Y T a ∧ CalibratedFit a e p m t

theorem scale_iff (t : ℝ) :
    Joint X Y T t ↔ ∃ z, lower X Y T ≤ z ∧ z ≤ upper X Y T ∧ AtScale z t := by
  constructor
  · rintro ⟨a, e, p, m, ha, hf⟩
    obtain ⟨hl,hu⟩ := (projection X Y T _).mp ⟨a,ha,rfl⟩
    exact ⟨_,hl,hu,(calibrated a t).mp ⟨e,p,m,hf⟩⟩
  · rintro ⟨z,hl,hu,hz⟩
    obtain ⟨a,ha,rfl⟩ := (projection X Y T z).mpr ⟨hl,hu⟩
    obtain ⟨e,p,m,hf⟩ := (calibrated a t).mpr hz
    exact ⟨a,e,p,m,ha,hf⟩

/-- The entire existence test, with no unknown calibration or integer left. -/
theorem joint_iff (t : ℝ) :
    Joint X Y T t ↔
      if t < 1 then Four (lower X Y T) (upper X Y T) t else lower X Y T ≤ upper X Y T := by
  rw [scale_iff]
  split
  · exact four_iff (lower_pos X Y T) ‹t < 1›
  · have ht : 1 ≤ t := le_of_not_gt ‹¬ t < 1›
    exact ⟨fun ⟨_,hl,hu,_⟩ => hl.trans hu, fun h =>
      ⟨_, le_rfl, h, large (lower_pos X Y T) ht⟩⟩

/-- At a feasible scale choose the least admissible index for each mass. -/
theorem recover {z t : ℝ} (ht : t < 1) (hl : lower X Y T ≤ z)
    (hc : Check (upper X Y T) z t) :
    ∃ a, Anchors X Y T a ∧ origin a = z ∧ CalibratedFit a
      (first (1 - t) z - 106) (first (1 - t) (z * protonFactor) - 90)
      (first (1 - t) (z * muonFactor) - 95) t := by
  have hz := (lower_pos X Y T).trans_le hl
  obtain ⟨a,ha,he⟩ := (projection X Y T z).mpr ⟨hl,hc.1⟩
  refine ⟨a,ha,he,?_⟩
  rw [coordinates,he,sub_add_cancel,sub_add_cancel,sub_add_cancel]
  have hp := sub_pos.mpr ht
  exact ⟨band_iff.mpr ⟨rise_ge hp hz,hc.2.1⟩,
    band_iff.mpr ⟨rise_ge hp (mul_pos hz proton_pos),hc.2.2.1⟩,
    band_iff.mpr ⟨rise_ge hp (mul_pos hz order.1),hc.2.2.2⟩⟩

def massLow (e p m : ℤ) (t : ℝ) :=
  max (boundary t 1 (e + 106)) (max (boundary t protonFactor (p + 90))
    (boundary t muonFactor (m + 95)))

def massHigh (e p m : ℤ) (t : ℝ) :=
  min (boundary (-t) 1 (e + 106)) (min (boundary (-t) protonFactor (p + 90))
    (boundary (-t) muonFactor (m + 95)))

theorem single_band {c : ℝ} (hc : 0 < c) (n : ℤ) (t z : ℝ) :
    Band t (z * c * phi ^ n) ↔ boundary t c n ≤ z ∧ z ≤ boundary (-t) c n := by
  rw [band_iff, boundary, boundary, sub_neg_eq_add, zpow_neg,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (zpow_pos phi_pos _),
    le_div_iff₀ (zpow_pos phi_pos _), div_le_iff₀ hc, le_div_iff₀ hc, mul_right_comm z]

theorem fixed_scale (a : ExternalCalibration) (e p m : ℤ) (t : ℝ) :
    CalibratedFit a e p m t ↔ massLow e p m t ≤ origin a ∧ origin a ≤ massHigh e p m t := by
  have he := single_band one_pos (e + 106) t (origin a)
  rw [mul_one] at he
  rw [coordinates, he, single_band proton_pos, single_band order.1]
  simp only [massLow, massHigh, max_le_iff, le_min_iff]
  tauto

/-- The fixed-assignment case can be tested without any logarithms. -/
theorem fixed_iff (e p m : ℤ) (t : ℝ) :
    (∃ a, Anchors X Y T a ∧ CalibratedFit a e p m t) ↔
    max (lower X Y T) (massLow e p m t) ≤ min (upper X Y T) (massHigh e p m t) := by
  constructor
  · rintro ⟨a,ha,hf⟩
    obtain ⟨hl,hu⟩ := (projection X Y T _).mp ⟨a,ha,rfl⟩
    obtain ⟨h₁,h₂⟩ := (fixed_scale a e p m t).mp hf
    exact (max_le hl h₁).trans (le_min hu h₂)
  · intro h
    obtain ⟨hu,hq⟩ := le_min_iff.mp h
    obtain ⟨a,ha,he⟩ := (projection X Y T _).mpr ⟨le_max_left _ _,hu⟩
    refine ⟨a, ha, ?_⟩
    rw [fixed_scale,he]
    exact ⟨le_max_right _ _,hq⟩

end
end RecognitionPhysics.Derivation.Constants.JointMassTest
