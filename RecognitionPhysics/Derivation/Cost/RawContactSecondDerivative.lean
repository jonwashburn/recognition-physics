import RecognitionPhysics.Derivation.Cost.RawContactDerivative
import RecognitionPhysics.Derivation.Cost.RawContactSlopeControl
import Mathlib.Analysis.Calculus.MeanValue

namespace RecognitionPhysics.Cost.RawContactTail

noncomputable section

theorem rawXCurvature_nonneg (s : ℝ) : 0 ≤ rawXCurvature s := by
  exact div_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) _)

theorem rawXCurvature_le_quarter (s : ℝ) : rawXCurvature s ≤ 1 / 4 := by
  have hr : 2 ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hrpos : 0 < Real.sqrt (s ^ 2 + 4) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg s])
  have hcube : (8 : ℝ) ≤ (Real.sqrt (s ^ 2 + 4)) ^ 3 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr 3 using 1 <;>
      norm_num
  rw [rawXCurvature]
  apply (div_le_iff₀ (pow_pos hrpos 3)).2
  nlinarith

theorem rawFCurvature_nonneg (s : ℝ) : 0 ≤ rawFCurvature s := by
  exact div_nonneg
    (add_nonneg (rawXCurvature_nonneg s) (rawXCurvature_nonneg (s + 1)))
    (by norm_num)

theorem rawFCurvature_le_quarter (s : ℝ) : rawFCurvature s ≤ 1 / 4 := by
  unfold rawFCurvature
  nlinarith [rawXCurvature_le_quarter s,
    rawXCurvature_le_quarter (s + 1)]

theorem rawFSlope_lipschitz_subtype :
    LipschitzWith ⟨1 / 4, by norm_num⟩ rawFSlope := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun x => (hasDerivAt_rawFSlope x).differentiableAt)
  intro x
  rw [(hasDerivAt_rawFSlope x).deriv]
  change |rawFCurvature x| ≤ (1 / 4 : ℝ)
  rw [abs_of_nonneg (rawFCurvature_nonneg x)]
  exact rawFCurvature_le_quarter x

end
end RecognitionPhysics.Cost.RawContactTail
