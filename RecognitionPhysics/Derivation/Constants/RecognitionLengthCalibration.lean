import RecognitionPhysics.Derivation.Constants.RecognitionGravityFreedom
import RecognitionPhysics.Derivation.Constants.AnchorCoordinates

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility JointCalibration

/-- Apply the public simultaneous action and gravity comparison with only
the proposed length input changed. Each target remains supplied. -/
def FitsAt (w : ℝ) (a : ExternalCalibration) : Prop :=
  hbar * action a = Derivation.hbar_codata ∧
    gravityAt w * gravitation a = Derivation.G_codata

theorem fits_iff {w : ℝ} (hw : 0 < w) (a : ExternalCalibration) :
    FitsAt w a ↔ actionRatio a = 1 ∧ gravityRatio a = 1 / w ^ 2 := by
  rw [FitsAt, actionRatio, gravityRatio, gravity_factor,
    div_eq_one_iff_eq Derivation.hbar_codata_ne_zero,
    div_eq_div_iff Derivation.G_codata_ne_zero (pow_ne_zero 2 (ne_of_gt hw)), one_mul]
  exact and_congr_right fun _ => by rw [mul_assoc, mul_comm (w ^ 2)]

theorem fit_unique {w : ℝ} (hw : 0 < w) : ∃! a, FitsAt w a := by
  simp only [fits_iff hw]
  exact unique_pair one_pos (by positivity)

theorem fits_native_iff (a : ExternalCalibration) :
    FitsAt lambda_rec a ↔
      hbar * action a = Derivation.hbar_codata ∧
      G * gravitation a = Derivation.G_codata := by
  rw [FitsAt, native_gravity]

theorem shared_fit_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∃ a, FitsAt u a ∧ FitsAt v a) ↔ u = v := by
  constructor
  · rintro ⟨a, h1, h2⟩
    have h := h1.2.trans h2.2.symm
    exact (gravity_eq_iff hu hv).mp (mul_right_cancel₀
      (ne_of_gt (show 0 < gravitation a from CalibrationInvariants.factor_pos _ _)) h)
  · rintro rfl
    obtain ⟨a, ha, _⟩ := fit_unique hu
    exact ⟨a, ha, ha⟩

/-- The third reference ratio fixes the proposed length if the other two
targets are fitted exactly. This specializes the public three-ratio law. -/
theorem triple_length_iff {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    (∃ a, FitsAt w a ∧ tickRatio a = t) ↔ w * (balancedRatio * t) = 1 := by
  simp only [fits_iff hw, and_assoc, triple_iff]
  have hv := mul_pos JointCalibration.balance_pos ht
  rw [and_iff_right one_pos, and_iff_right (show (0 : ℝ) < 1 / w ^ 2 by positivity),
    and_iff_right ht, one_mul, div_eq_iff (by positivity), mul_comm, ← mul_pow]
  have h := sq_eq_sq₀ (mul_pos hw hv).le (show (0 : ℝ) ≤ 1 by norm_num)
  rw [one_pow] at h
  exact Eq.comm.trans h

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
