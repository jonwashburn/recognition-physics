import RecognitionPhysics.Derivation.Constants.EnergyCalibrationTarget

namespace RecognitionPhysics.Derivation.Constants.CalibrationIdentification

open RSNativeUnits EnergyCalibrationTarget

noncomputable section

def calibrated (s e : ℝ) (hs : 0 < s) (he : 0 < e) : ExternalCalibration where
  seconds_per_tick := s
  meters_per_voxel := 299792458 * s
  joules_per_coh := e
  seconds_pos := hs
  meters_pos := by positivity
  joules_pos := he
  speed_consistent := mul_div_cancel_right₀ _ hs.ne.symm

theorem meters_forced (a : ExternalCalibration) :
    a.meters_per_voxel = 299792458 * a.seconds_per_tick :=
  (div_eq_iff a.seconds_pos.ne.symm).mp a.speed_consistent

theorem calibration_ext {a b : ExternalCalibration}
    (hs : a.seconds_per_tick = b.seconds_per_tick)
    (he : a.joules_per_coh = b.joules_per_coh) : a = b := by
  have hm : a.meters_per_voxel = b.meters_per_voxel := by
    rw [meters_forced a, meters_forced b, hs]
  cases a
  cases b
  congr

def calibrationParameters :
    ExternalCalibration ≃ {s : ℝ // 0 < s} × {e : ℝ // 0 < e} where
  toFun a := (⟨a.seconds_per_tick, a.seconds_pos⟩, ⟨a.joules_per_coh, a.joules_pos⟩)
  invFun p := calibrated p.1 p.2 p.1.property p.2.property
  left_inv _ := calibration_ext rfl rfl
  right_inv _ := rfl

def readings (t : Time) (E : Energy) (a : ExternalCalibration) : ℝ × ℝ :=
  (to_seconds a t, to_joules a E)

theorem readings_injective_iff (t : Time) (E : Energy) :
    Function.Injective (readings t E) ↔ t ≠ 0 ∧ E ≠ 0 := by
  constructor
  · intro h
    constructor
    · intro ht
      have heq : calibrated 1 1 (by norm_num) (by norm_num) =
        calibrated 2 1 (by norm_num) (by norm_num) := h (by simp [readings, ht, calibrated])
      have hf := congrArg ExternalCalibration.seconds_per_tick heq
      norm_num [calibrated] at hf
    · intro hE
      have heq : calibrated 1 1 (by norm_num) (by norm_num) =
        calibrated 1 2 (by norm_num) (by norm_num) := h (by simp [readings, hE, calibrated])
      have hf := congrArg ExternalCalibration.joules_per_coh heq
      norm_num [calibrated] at hf
  · rintro ⟨ht, hE⟩ a b h
    exact calibration_ext (mul_left_cancel₀ ht (congrArg Prod.fst h))
      (mul_left_cancel₀ hE (congrArg Prod.snd h))

theorem measured_pair_iff {t E x y : ℝ} (ht : 0 < t) (hE : 0 < E) :
    (∃! a, readings t E a = (x, y)) ↔ 0 < x ∧ 0 < y := by
  constructor
  · rintro ⟨a, h, _⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨mul_pos ht a.seconds_pos, mul_pos hE a.joules_pos⟩
  · rintro ⟨hx, hy⟩
    let a := calibrated (x / t) (y / E) (div_pos hx ht) (div_pos hy hE)
    have ha : readings t E a = (x, y) := by
      simp [readings, a, calibrated, mul_div_cancel₀ _ ht.ne.symm, mul_div_cancel₀ _ hE.ne.symm]
    exact ⟨a, ha, fun _ hb => (readings_injective_iff t E).mpr ⟨ht.ne.symm, hE.ne.symm⟩ (hb.trans ha.symm)⟩

theorem cost_sample_iff {Ev : Type*} {r : Ev → ℝ} {E : Ev → Energy}
    (h : CostIsEnergyTarget r E) (t : Time) (i : Ev) :
    Function.Injective (readings t (E i)) ↔ t ≠ 0 ∧ r i ≠ 1 := by
  rw [readings_injective_iff, (h i).2, and_congr_right_iff]
  intro _
  exact ⟨fun hn heq => hn (heq ▸ Cost.Jcost_unit0),
    fun hn => (Cost.Jcost_pos_of_ne_one _ (h i).1 hn).ne.symm⟩

theorem energy_table_iff {Ev : Type*} {r : Ev → ℝ} {E : Ev → Energy}
    (h : CostIsEnergyTarget r E) (J : Ev → ℝ) (i : Ev) (hi : r i ≠ 1) :
    (∃! k : ℝ, 0 < k ∧ ∀ j, J j = E j * k) ↔
      0 < J i ∧ ∀ j, J j * Cost.Jcost (r i) = J i * Cost.Jcost (r j) := by
  have hpos : 0 < E i := by
    rw [(h i).2]
    exact Cost.Jcost_pos_of_ne_one _ (h i).1 hi
  constructor
  · rintro ⟨k, ⟨hk, heq⟩, _⟩
    refine ⟨(heq i).symm ▸ mul_pos hpos hk, fun j => ?_⟩
    rw [heq i, heq j, (h i).2, (h j).2]
    ring
  · rintro ⟨hJ, hc⟩
    refine ⟨J i / E i, ⟨div_pos hJ hpos, fun j => ?_⟩, ?_⟩
    · rw [← mul_div_assoc, eq_div_iff hpos.ne.symm, (h i).2, (h j).2, mul_comm (Cost.Jcost (r j))]
      exact hc j
    · rintro k ⟨_, hk⟩
      rw [eq_div_iff hpos.ne.symm, hk i, mul_comm]

end

end RecognitionPhysics.Derivation.Constants.CalibrationIdentification
