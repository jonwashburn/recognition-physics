import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Quaternion

theorem fixed_rest_breaks_one_hand_turn (x g : ℍ[ℝ]) (hx : x ≠ 0) (hg0 : g ≠ 0) (hg : g ≠ 1) : x ≠ x * g⁻¹ := by
  intro h
  have h2 : x * g = x * 1 := by
    calc x * g = (x * g⁻¹) * g := by rw [← h]
      _ = x * 1 := by rw [mul_assoc, inv_mul_cancel₀ hg0]
  exact hg (mul_left_cancel₀ hx h2)

theorem held_rest_keeps_one_hand_turn (x y H g : ℍ[ℝ]) (h : x + y * H = 0) : x * g + y * (H * g) = 0 := by
  rw [← mul_assoc, ← add_mul, h, zero_mul]

theorem the_turn_moves_the_held_rest (H g : ℍ[ℝ]) (hH : H ≠ 0) (hg : g ≠ 1) : H * g ≠ H := by
  intro h
  have h2 : H * g = H * 1 := by rw [h, mul_one]
  exact hg (mul_left_cancel₀ hH h2)

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
