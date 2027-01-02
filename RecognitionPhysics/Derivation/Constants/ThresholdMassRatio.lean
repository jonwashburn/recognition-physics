import RecognitionPhysics.Derivation.Constants.RecognitionThresholdExamples
import RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant

/-! # The dimensionless mass comparison at a threshold reading

The reference action, speed and external gravity target stay fixed.
The proposed native gravity coefficient is gravityAt w throughout.
The original G occurs in the denominator as a fixed reference.
-/

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

open RSNativeUnits JointCalibration NativeScaleCompatibility ElectronGravityInvariant
open Derivation

noncomputable section

variable {H : Type*} [AddCommGroup H]

/-- Ratio of the external dimensionless target to the native value at unit length. -/
def massFactor (m u : ℝ) : ℝ :=
  coupling G_codata u hbar_codata c_codata / coupling G m hbar 1

theorem native_coupling_pos {m : ℝ} (hm : 0 < m) : 0 < coupling G m hbar 1 :=
  div_pos (mul_pos G_pos (pow_pos hm _)) (mul_pos hbar_pos one_pos)

theorem massFactor_pos {m u : ℝ} (hm : 0 < m) (hu : 0 < u) : 0 < massFactor m u :=
  div_pos (div_pos (mul_pos G_codata_pos (pow_pos hu _)) (mul_pos hbar_codata_pos c_codata_pos))
    (native_coupling_pos hm)

theorem converted_pos (a : ExternalCalibration) {m : ℝ} (hm : 0 < m) : 0 < to_kg a m := by
  rw [to_kg]
  exact div_pos (mul_pos hm a.joules_pos) (by norm_num)

theorem target_injective {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    coupling G_codata u hbar_codata c_codata = coupling G_codata v hbar_codata c_codata ↔
      u = v := by
  have p := ne_of_gt (mul_pos hbar_codata_pos c_codata_pos)
  rw [coupling,coupling,div_eq_div_iff p p]
  constructor
  · intro h
    have e := mul_left_cancel₀ G_codata_ne_zero (mul_right_cancel₀ p h)
    nlinarith
  rintro rfl
  rfl

theorem factor_cancels {m w : ℝ} (hm : 0 < m) (a : ExternalCalibration) :
    coupling (gravityAt w * NormalizationCalibration.gravitation a) (to_kg a m)
      (hbar * NormalizationCalibration.action a) c_codata / coupling G m hbar 1 = w ^ 2 := by
  rw [calibration_cancels,gravity_factor,div_eq_iff (ne_of_gt (native_coupling_pos hm))]
  unfold coupling
  ring

/-- A supplied positive mass target identifies the squared length once both
external action and gravity targets are fitted at that same length. -/
theorem converted_iff {m u w : ℝ} {a : ExternalCalibration} (hm : 0 < m) (hu : 0 < u)
    (hf : FitsAt w a) : to_kg a m = u ↔ massFactor m u = w ^ 2 := by
  have e := factor_cancels (w := w) hm a
  rw [hf.1,hf.2] at e
  have z := ne_of_gt (native_coupling_pos hm)
  rw [massFactor,← e,div_eq_div_iff z z]
  constructor
  · intro d
    rw [d]
  intro d
  exact (target_injective (converted_pos a hm) hu).mp (mul_right_cancel₀ z d.symm)

theorem length_from_mass {m u w : ℝ} {a : ExternalCalibration} (hm : 0 < m) (hu : 0 < u)
    (hw : 0 < w) (hf : FitsAt w a) :
    to_kg a m = u ↔ w = Real.sqrt (massFactor m u) := by
  rw [converted_iff hm hu hf]
  constructor
  · intro e
    rw [e,Real.sqrt_sq hw.le]
  intro e
  rw [e,Real.sq_sqrt (massFactor_pos hm hu).le]

/-- Threshold, two calibrated anchors, and one supplied mass comparison. -/
def ThresholdFit (b : ℝ) (L : H →+ ℝ) (e : H) (m u : ℝ)
    (p : (H →+ ℝ) × ExternalCalibration) : Prop :=
  ThresholdAgreement b L p.1 ∧ FitsAt (p.1 e) p.2 ∧ to_kg p.2 m = u

theorem factor_identities {L M : H →+ ℝ} {e : H} {b m u : ℝ} {a : ExternalCalibration}
    (hb : Balanced b (L e)) (hm : 0 < m) (hu : 0 < u) (h : ThresholdFit b L e m u (M,a)) :
    massFactor m u = M e ^ 2 ∧ gravityAt (M e) = massFactor m u * G ∧
      massFactor m u * (balancedRatio * tickRatio a) ^ 2 = 1 ∧ 1 < tickRatio a := by
  have he : 0 < M e := threshold_preserves hb h.1 e hb.1
  have l : massFactor m u = M e ^ 2 := (converted_iff hm hu h.2.1).mp h.2.2
  have z := (triple_length_iff he (tick_pos a)).mp ⟨a,h.2.1,rfl⟩
  exact ⟨l,by rw [gravity_factor,l],by rw [l,← mul_pow,z,one_pow],
    nominal_excluded hb h.1 h.2.1⟩

theorem reading_from_mass {L M : H →+ ℝ} {e : H} {b m u : ℝ} {a : ExternalCalibration}
    (hb : Balanced b (L e)) (hm : 0 < m) (hu : 0 < u) (h : ThresholdFit b L e m u (M,a)) :
    M = byCut L (L e / Real.sqrt (massFactor m u)) := by
  have he : 0 < M e := threshold_preserves hb h.1 e hb.1
  have l := (length_from_mass hm hu he h.2.1).mp h.2.2
  have z := (triple_length_iff he (tick_pos a)).mp ⟨a,h.2.1,rfl⟩
  have v : M = byCut L (L e * (balancedRatio * tickRatio a)) :=
    readout_from_fit hb (tick_pos a) h.1 h.2.1 rfl
  conv_lhs => rw [v]
  rw [← l]
  congr 1
  rw [eq_div_iff (ne_of_gt he),mul_assoc,mul_comm _ (M e),z,mul_one]

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
