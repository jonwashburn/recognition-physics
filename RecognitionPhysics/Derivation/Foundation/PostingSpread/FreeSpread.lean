import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem spread_after (a b : E) (t m : ℝ) :
    ‖a + ((t / m : ℝ) : ℂ) • b‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * (t / m) * (inner ℂ a b).re + (t / m) ^ 2 * ‖b‖ ^ 2 := by
  rw [@norm_add_sq ℂ, norm_smul, inner_smul_right, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have : (((t / m : ℝ) : ℂ) * inner ℂ a b).re = (t / m) * (inner ℂ a b).re := by
    rw [Complex.re_ofReal_mul]
  rw [RCLike.re_to_complex, this]
  ring

theorem spread_after_uncorrelated (a b : E) (t m : ℝ) (h : (inner ℂ a b).re = 0) :
    ‖a + ((t / m : ℝ) : ℂ) • b‖ ^ 2 = ‖a‖ ^ 2 + (t * ‖b‖ / m) ^ 2 := by
  rw [spread_after, h]
  ring

theorem free_spreading_ge (a b : E) (t m ħ : ℝ) (hm : 0 < m) (hx : 0 < ‖a‖) (hħ : 0 ≤ ħ)
    (h : (inner ℂ a b).re = 0) (hlaw : ħ / 2 ≤ ‖a‖ * ‖b‖) :
    ‖a‖ ^ 2 + (ħ * t / (2 * m * ‖a‖)) ^ 2 ≤ ‖a + ((t / m : ℝ) : ℂ) • b‖ ^ 2 := by
  rw [spread_after_uncorrelated a b t m h]
  have hb : ħ / (2 * ‖a‖) ≤ ‖b‖ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h0 : 0 ≤ ħ / (2 * ‖a‖) := by positivity
  have e1 : ħ * t / (2 * m * ‖a‖) = (ħ / (2 * ‖a‖)) * t / m := by field_simp
  have e2 : t * ‖b‖ / m = ‖b‖ * t / m := by ring
  rw [e1, e2, div_pow, div_pow, mul_pow, mul_pow]
  have hsq : (ħ / (2 * ‖a‖)) ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ h0 hb 2
  have hm2 : 0 < m ^ 2 := by positivity
  have : (ħ / (2 * ‖a‖)) ^ 2 * t ^ 2 / m ^ 2 ≤ ‖b‖ ^ 2 * t ^ 2 / m ^ 2 := by
    apply div_le_div_of_nonneg_right _ hm2.le
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
  linarith

theorem least_released (a b : E) (t m ω : ℝ) (hm : m ≠ 0) (h : (inner ℂ a b).re = 0)
    (hleast : ‖b‖ = m * ω * ‖a‖) :
    ‖a + ((t / m : ℝ) : ℂ) • b‖ ^ 2 = ‖a‖ ^ 2 * (1 + ω ^ 2 * t ^ 2) := by
  rw [spread_after_uncorrelated a b t m h, hleast]
  field_simp

end RecognitionPhysics.Derivation.Foundation.PostingSpread
