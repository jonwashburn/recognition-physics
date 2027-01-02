import RecognitionPhysics.Derivation.Constants.RecognitionThresholdUniqueness
import RecognitionPhysics.Derivation.Constants.RecognitionLengthCalibration

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open RSNativeUnits JointCalibration NativeScaleCompatibility
variable {H : Type*} [AddCommGroup H]

/-- The action and gravity comparisons can always be met for a particular
threshold-compatible reading if the external calibration may be chosen. -/
theorem pair_for_each {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (hm : ThresholdAgreement b L M) :
    ∃! a, FitsAt (M e) a :=
  fit_unique (threshold_preserves hb hm e hb.1)

theorem shared_native_iff {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (hm : ThresholdAgreement b L M) :
    (∃ a, FitsAt (M e) a ∧ FitsAt lambda_rec a) ↔ SameStep M e :=
  shared_fit_iff (threshold_preserves hb hm e hb.1) lambda_rec_pos

/-- A supplied third ratio fixes the candidate reading globally. -/
theorem readout_from_fit {L M : H →+ ℝ} {e : H} {b t : ℝ}
    (hb : Balanced b (L e)) (ht : 0 < t) (hm : ThresholdAgreement b L M)
    {a : ExternalCalibration} (hf : FitsAt (M e) a) (ha : tickRatio a = t) :
    M = byCut L (L e * (balancedRatio * t)) := by
  obtain ⟨u, ⟨hu, hM⟩, _⟩ := (cuts_classify hb).mp hm
  have h := (triple_length_iff (threshold_preserves hb hm e hb.1) ht).mp ⟨a, hf, ha⟩
  rw [hM] at h
  change L e / u * (balancedRatio * t) = 1 at h
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq (ne_of_gt (lt_of_lt_of_le hb.1 hu.1))] at h
  rw [hM, h]

/-- Exact existence and uniqueness test for a threshold reading and an
external calibration that together realize all three supplied ratios. -/
theorem triple_cut_iff {L : H →+ ℝ} {e : H} {b t : ℝ}
    (hb : Balanced b (L e)) (ht : 0 < t) :
    (∃! p : (H →+ ℝ) × ExternalCalibration,
      ThresholdAgreement b L p.1 ∧ FitsAt (p.1 e) p.2 ∧ tickRatio p.2 = t) ↔
    Cut L e (L e * (balancedRatio * t)) := by
  have hp := mul_pos hb.1 (mul_pos JointCalibration.balance_pos ht)
  constructor
  · rintro ⟨⟨M,a⟩, ⟨hm,hf,ha⟩, _⟩
    apply (cut_iff hb hp).mp
    rw [← readout_from_fit hb ht hm hf ha]
    exact hm
  · intro hc
    let M := byCut L (L e * (balancedRatio * t))
    have hm : ThresholdAgreement b L M := (cut_iff hb hp).mpr hc
    have h : M e * (balancedRatio * t) = 1 := by
      change L e / (L e * (balancedRatio * t)) * (balancedRatio * t) = 1
      rw [div_mul_eq_mul_div, div_self (ne_of_gt hp)]
    obtain ⟨a,hf,ha⟩ := (triple_length_iff (threshold_preserves hb hm e hb.1) ht).mpr h
    refine ⟨⟨M,a⟩, ⟨hm,hf,ha⟩, ?_⟩
    rintro ⟨N,c⟩ ⟨hn,hg,htc⟩
    have hnM : N = M := readout_from_fit hb ht hn hg htc
    subst N
    exact Prod.ext rfl ((pair_for_each hb hm).unique hg hf)

/-- Even allowing every threshold-compatible length, the three unit
targets remain incompatible. -/
theorem nominal_excluded {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (hm : ThresholdAgreement b L M)
    {a : ExternalCalibration} (hf : FitsAt (M e) a) : 1 < tickRatio a := by
  have hc : M e ≤ 1 := le_of_not_gt (fun h =>
    lt_irrefl _ (((threshold_iff hb).mp hm e).mpr h))
  have he := threshold_preserves hb hm e hb.1
  have h := (triple_length_iff he (tick_pos a)).mp ⟨a, hf, rfl⟩
  by_contra! hle
  have hsmall : balancedRatio * tickRatio a < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right JointCalibration.balance_pos.le hle) balance_lt_one
  have hh := mul_lt_mul_of_pos_left hsmall he
  nlinarith

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
