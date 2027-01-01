import Mathlib
import RecognitionPhysics.Derivation.Constants.GapWeight
import RecognitionPhysics.Derivation.Constants.PhiTightBracket

namespace RecognitionPhysics.Derivation.Constants

theorem w8_matches_certified :
    (2.490564399 : ℝ) < w8_from_eight_tick ∧ w8_from_eight_tick < (2.490572090 : ℝ) := by
  obtain ⟨hp, hp'⟩ := PhiLadder.phi_bracket_tight
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg 2
  have hr : 1.414213562 < Real.sqrt 2 := by nlinarith
  have hr' : Real.sqrt 2 < 1.414213563 := by nlinarith
  have ha : 0 < 204 + 130 * Real.sqrt 2 := by positivity
  unfold w8_from_eight_tick
  constructor
  · linarith [mul_lt_mul_of_pos_left hp' ha]
  · linarith [mul_lt_mul_of_pos_left hp ha]

theorem w8_value : abs (w8_from_eight_tick - 2.490569275454) < 5e-6 := by
  have h := w8_matches_certified
  rw [abs_lt]
  constructor <;> linarith

end RecognitionPhysics.Derivation.Constants
