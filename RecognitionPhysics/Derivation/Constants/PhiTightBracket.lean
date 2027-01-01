import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.PhiLadderFibonacci

namespace RecognitionPhysics.Derivation
namespace Constants
namespace PhiLadder

theorem sqrt5_lower_tight : (2.2360679774997896 : ℝ) < Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith [h5, hnn, sq_nonneg (Real.sqrt 5 - 2.2360679774997896)]

theorem sqrt5_upper_tight : Real.sqrt 5 < 2.2360679774997898 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith [h5, hnn, sq_nonneg (Real.sqrt 5 - 2.2360679774997898)]

theorem phi_bracket_tight :
    (1.6180339887498948 : ℝ) < phi ∧ phi < 1.6180339887498949 := by
  unfold phi
  exact ⟨by linarith [sqrt5_lower_tight], by linarith [sqrt5_upper_tight]⟩

theorem phi_inv_bracket_tight :
    (0.6180339887498948 : ℝ) < phi⁻¹ ∧ phi⁻¹ < 0.6180339887498949 := by
  rw [phi_inv_eq_sub_one]
  obtain ⟨hlo, hhi⟩ := phi_bracket_tight
  exact ⟨by linarith, by linarith⟩

theorem phi_inv_literal_tight :
    |(0.618033988750 : ℝ) - phi⁻¹| < 2e-13 := by
  obtain ⟨hlo, hhi⟩ := phi_inv_bracket_tight
  rw [abs_lt]
  exact ⟨by norm_num; linarith, by norm_num; linarith⟩

end PhiLadder
end Constants
end RecognitionPhysics.Derivation
