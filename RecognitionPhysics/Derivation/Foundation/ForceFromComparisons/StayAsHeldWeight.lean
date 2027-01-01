import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

theorem one_number_two_readings (D ω : ℝ) (hD : D < 6) :
    (1 + ω) / 4 = (8 - D) / (18 - 3 * D) ↔ ω = (14 - D) / (18 - 3 * D) := by
  have h : (18 - 3 * D) ≠ 0 := by intro h; linarith
  constructor
  · intro e
    rw [div_eq_div_iff (by norm_num : (4 : ℝ) ≠ 0) h] at e
    rw [eq_div_iff h]
    linear_combination e
  · intro e
    rw [e, eq_div_iff h]
    have h2 : (14 - D) / (18 - 3 * D) * (18 - 3 * D) = 14 - D := div_mul_cancel₀ (14 - D) h
    linear_combination h2 / 4

theorem adopted_stay_as_held_weight :
    (86985 : ℚ) / 100000 <
        (14 - 4 * (1040378 / 1000000 : ℚ) / (1040378 / 1000000 + 3)) /
          (18 - 3 * (4 * (1040378 / 1000000 : ℚ) / (1040378 / 1000000 + 3))) ∧
      (14 - 4 * (1040378 / 1000000 : ℚ) / (1040378 / 1000000 + 3)) /
          (18 - 3 * (4 * (1040378 / 1000000 : ℚ) / (1040378 / 1000000 + 3))) < 86992 / 100000 := by
  norm_num

theorem adopted_stay_held_weight_exact (K : ℝ) (hK : 0 < K) :
    (14 - 4 * K / (K + 3)) / (18 - 3 * (4 * K / (K + 3))) = (5 * K + 21) / (3 * K + 27) ∧
      (5 * (1 : ℝ) + 21) / (3 * 1 + 27) = 13 / 15 ∧ (1 + (13 : ℝ) / 15) / 4 = 7 / 15 := by
  have h3 : K + 3 ≠ 0 := by positivity
  have h27 : 3 * K + 27 ≠ 0 := by positivity
  have hden : 18 - 3 * (4 * K / (K + 3)) ≠ 0 := by
    rw [show 18 - 3 * (4 * K / (K + 3)) = (6 * K + 54) / (K + 3) by field_simp; ring]
    exact div_ne_zero (by positivity) h3
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [div_eq_div_iff hden h27]
  field_simp
  ring

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
