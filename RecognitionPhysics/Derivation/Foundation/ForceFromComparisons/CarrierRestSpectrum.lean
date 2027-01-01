import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.HeldColumnRest

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable section

theorem moveCost_eq_zero_iff (g g' v w₁ w₂ w₃ b : ℝ) (hg : g ≠ 0) (hv : v ≠ 0) :
    moveCost g g' v w₁ w₂ w₃ b = 0 ↔ (w₁ = 0 ∧ w₂ = 0 ∧ g' * b = g * w₃) := by
  rw [rest_formula]
  have hg2 : 0 < g ^ 2 := by positivity
  have hv2 : 0 < v ^ 2 := by positivity
  constructor
  · intro h
    have h1 : 0 ≤ g ^ 2 * v ^ 2 * (w₁ ^ 2 + w₂ ^ 2) / 4 := by positivity
    have h2 : 0 ≤ v ^ 2 * (g' * b - g * w₃) ^ 2 / 4 := by positivity
    have e1 : g ^ 2 * v ^ 2 * (w₁ ^ 2 + w₂ ^ 2) = 0 := by linarith
    have e2 : v ^ 2 * (g' * b - g * w₃) ^ 2 = 0 := by linarith
    have e1' : w₁ ^ 2 + w₂ ^ 2 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h (mul_pos hg2 hv2).ne'
      · exact h
    have e2' : (g' * b - g * w₃) ^ 2 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h hv2.ne'
      · exact h
    have s1 : w₁ ^ 2 = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
    have s2 : w₂ ^ 2 = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
    refine ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp s1, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp s2, ?_⟩
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e2'
    linarith
  · rintro ⟨rfl, rfl, h⟩
    have : g' * b - g * w₃ = 0 := by linarith
    rw [this]; ring

theorem moveCost_pos_iff (g g' v w₁ w₂ w₃ b : ℝ) (hg : g ≠ 0) (hv : v ≠ 0) :
    0 < moveCost g g' v w₁ w₂ w₃ b ↔ ¬ (w₁ = 0 ∧ w₂ = 0 ∧ g' * b = g * w₃) := by
  have h0 : 0 ≤ moveCost g g' v w₁ w₂ w₃ b := by rw [rest_formula]; positivity
  rw [← moveCost_eq_zero_iff g g' v w₁ w₂ w₃ b hg hv]
  constructor
  · intro h he; linarith
  · intro h; exact lt_of_le_of_ne h0 (Ne.symm h)

theorem charged_rest_any_phase (g g' v w₁ w₂ : ℝ) (h : w₁ ^ 2 + w₂ ^ 2 = 1) :
    moveCost g g' v w₁ w₂ 0 0 = g ^ 2 * v ^ 2 / 4 := by
  rw [rest_formula, h]; ring

theorem neutral_rest_split (g g' v w₃ b : ℝ) :
    moveCost g g' v 0 0 w₃ b + v ^ 2 * (g' * w₃ + g * b) ^ 2 / 4 = (g ^ 2 + g' ^ 2) * v ^ 2 / 4 * (w₃ ^ 2 + b ^ 2) := by
  rw [rest_formula]; ring

theorem neutral_rest_le_z (g g' v w₃ b : ℝ) (hu : w₃ ^ 2 + b ^ 2 = 1) :
    moveCost g g' v 0 0 w₃ b ≤ (g ^ 2 + g' ^ 2) * v ^ 2 / 4 := by
  have h := neutral_rest_split g g' v w₃ b
  rw [hu, mul_one] at h
  have : 0 ≤ v ^ 2 * (g' * w₃ + g * b) ^ 2 / 4 := by positivity
  linarith

theorem neutral_rest_eq_z_iff (g g' v w₃ b : ℝ) (hv : v ≠ 0) (hu : w₃ ^ 2 + b ^ 2 = 1) :
    moveCost g g' v 0 0 w₃ b = (g ^ 2 + g' ^ 2) * v ^ 2 / 4 ↔ g' * w₃ + g * b = 0 := by
  have h := neutral_rest_split g g' v w₃ b
  rw [hu, mul_one] at h
  have hv2 : 0 < v ^ 2 := by positivity
  constructor
  · intro he
    have h1 : v ^ 2 * (g' * w₃ + g * b) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hv2.ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  · intro he
    have h0 : v ^ 2 * (g' * w₃ + g * b) ^ 2 / 4 = 0 := by rw [he]; ring
    linarith

theorem neutral_rate_le_z_rate (g g' v w₃ b w E EZ : ℝ) (hw : 0 < w) (hu : w₃ ^ 2 + b ^ 2 = 1)
    (h : 2 * Real.cosh E = 2 + moveCost g g' v 0 0 w₃ b / w)
    (hZ : 2 * Real.cosh EZ = 2 + ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) / w) :
    |E| ≤ |EZ| := by
  rw [← Real.cosh_le_cosh]
  have h1 := neutral_rest_le_z g g' v w₃ b hu
  have h2 : moveCost g g' v 0 0 w₃ b / w ≤ ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) / w := div_le_div_of_nonneg_right h1 hw.le
  linarith

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
