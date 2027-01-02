import RecognitionPhysics.Derivation.Constants.PlanckUnitAudit
import RecognitionPhysics.Derivation.Constants.AnchorCoordinates

/-!
# Joint readings of the native Planck triple and two anchors

Read the native entries directly with to_meters, to_seconds and to_kg.
The reference scales are reconstructed from the same three supplied
reference values as in ScaleReconstruction.prescribed_inputs_iff.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.PlanckReadouts

open PlanckUnitAudit ScaleReconstruction Derivation RSNativeUnits CalibrationInvariants
open NormalizationCalibration NativeScaleCompatibility JointCalibration

def lengthRatio (a : ExternalCalibration) := to_meters a planckLength_rs / planck_length

def timeRatio (a : ExternalCalibration) := to_seconds a planckTime_rs / planck_time

def massRatio (a : ExternalCalibration) := to_kg a planckMass_rs / planck_mass

theorem time_pos (a : ExternalCalibration) : 0 < timeRatio a :=
  div_pos (mul_pos native_time_pos a.seconds_pos) planck_time_pos

theorem mass_pos (a : ExternalCalibration) : 0 < massRatio a :=
  div_pos (div_pos (mul_pos native_mass_pos a.joules_pos) (by norm_num)) planck_mass_pos

theorem external_iff (a : ExternalCalibration) (w : ℝ) :
    Matches c_codata (hbar * action a) (G * gravitation a)
      (w * to_meters a planckLength_rs, w * to_seconds a planckTime_rs,
        to_kg a planckMass_rs) ↔ w = root := by
  have hc : Constants.c * factor Dimensions.dim_c a = c_codata :=
    (converted_units a Constants.c).2.2.2.1.trans
      (by rw [to_m_per_s, a.speed_consistent, Constants.c, one_mul]; rfl)
  have hh := free_units_iff w a.meters_pos a.seconds_pos
    (div_pos a.joules_pos (show (0:ℝ) < 299792458 ^ 2 by norm_num))
  change Matches (Constants.c * factor Dimensions.dim_c a) (hbar * action a)
    (G * gravitation a) _ ↔ _ at hh
  rw [hc] at hh
  simpa only [converted, nativeTriple, to_meters, to_seconds, to_kg, mul_assoc,
    ← mul_div_assoc] using hh

theorem normalized (a : ExternalCalibration) :
    Matches 1 (actionRatio a) (gravityRatio a)
      (root * lengthRatio a, root * timeRatio a, massRatio a) := by
  have ref := (prescribed_inputs_iff _).mpr rfl
  rw [matches_dimensions] at ref
  obtain ⟨hl,ht,hm,hc,hh,hg⟩ := ref
  rw [← convert_iff _ _ _ _ hl ht hm, hc, hh, hg, one_mul,
    actionRatio, gravityRatio, div_mul_cancel₀ _ hbar_codata_ne_zero,
    div_mul_cancel₀ _ G_codata_ne_zero]
  simp only [converted, lengthRatio, timeRatio, massRatio, mul_assoc,
    div_mul_cancel₀ _ hl.ne.symm, div_mul_cancel₀ _ ht.ne.symm, div_mul_cancel₀ _ hm.ne.symm]
  exact (external_iff a root).mpr rfl

theorem same_ratio (a : ExternalCalibration) : lengthRatio a = timeRatio a := by
  obtain ⟨_,ht,_,hc,_,_⟩ := normalized a
  exact mul_left_cancel₀ root_pos.ne.symm ((div_eq_one_iff_eq ht.ne.symm).mp hc)

theorem anchors (a : ExternalCalibration) :
    actionRatio a = root * timeRatio a * massRatio a ∧
    gravityRatio a = root * timeRatio a / massRatio a := by
  have h := normalized a
  rw [same_ratio] at h
  obtain ⟨_,ht,hm,_,hh,hg⟩ := h
  constructor
  · rw [← hh]
    field_simp
  · rw [← hg]
    field_simp

theorem product (a : ExternalCalibration) :
    actionRatio a * gravityRatio a = (root * timeRatio a) ^ 2 := by
  have hp := mass_pos a
  rw [(anchors a).1, (anchors a).2]
  field_simp

theorem equal_anchors (a : ExternalCalibration) (x : ℝ) :
    (actionRatio a = x ∧ gravityRatio a = x) ↔
      root * timeRatio a = x ∧ massRatio a = 1 := by
  constructor
  · rintro ⟨hx,hy⟩
    have hp := action_pos a
    rw [hx] at hp
    have ht : root * timeRatio a = x := by
      apply (sq_eq_sq₀ (mul_pos root_pos (time_pos a)).le hp.le).mp
      rw [← product, hx, hy, sq]
    refine ⟨ht, mul_left_cancel₀ hp.ne.symm ?_⟩
    rw [mul_one, ← ht, ← (anchors a).1, ht, hx]
  · rintro ⟨ht,hm⟩
    rw [(anchors a).1, (anchors a).2, ht, hm, mul_one, div_one]
    exact ⟨rfl,rfl⟩

theorem identify {a b : ExternalCalibration} (ht : timeRatio a = timeRatio b)
    (hm : massRatio a = massRatio b) : a = b :=
  pair_ext (by rw [(anchors a).1, (anchors b).1, ht, hm])
    (by rw [(anchors a).2, (anchors b).2, ht, hm])

/-- The five readings may be specified together. There is at most one
calibration, and the three equations are the only consistency tests. -/
theorem readings_iff (x y l t m : ℝ) :
    (∃! a, actionRatio a = x ∧ gravityRatio a = y ∧ lengthRatio a = l ∧
      timeRatio a = t ∧ massRatio a = m) ↔
    0 < t ∧ 0 < m ∧ l = t ∧ x = root * t * m ∧ y = root * t / m := by
  constructor
  · rintro ⟨a, ⟨rfl,rfl,rfl,rfl,rfl⟩, _⟩
    exact ⟨time_pos a, mass_pos a, same_ratio a, anchors a⟩
  · rintro ⟨ht,hm,hl,rfl,rfl⟩
    subst l
    have hp := mul_pos root_pos ht
    obtain ⟨a, ⟨hx,hy⟩, hu⟩ := unique_pair (mul_pos hp hm) (div_pos hp hm)
    have he : root * timeRatio a = root * t := by
      apply (sq_eq_sq₀ (mul_pos root_pos (time_pos a)).le hp.le).mp
      rw [← product, hx, hy]
      field_simp
    have htime := mul_left_cancel₀ root_pos.ne.symm he
    have hmass : massRatio a = m := by
      apply mul_left_cancel₀ hp.ne.symm
      rw [← he, ← (anchors a).1, hx, he]
    refine ⟨a, ⟨hx,hy,(same_ratio a).trans htime,htime,hmass⟩, ?_⟩
    exact fun b hb => hu b ⟨hb.1,hb.2.1⟩

end RecognitionPhysics.Derivation.Constants.PlanckReadouts

end
