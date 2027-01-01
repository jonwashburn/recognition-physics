import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

open scoped InnerProductSpace

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def secondOrder (a b : E) : ℝ := ‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2

def thirdOrder (a b c : E) : ℝ :=
  ‖a + b + c‖ ^ 2 - ‖a + b‖ ^ 2 - ‖a + c‖ ^ 2 - ‖b + c‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2

theorem secondOrder_eq (a b : E) : secondOrder a b = 2 * RCLike.re ⟪a, b⟫_𝕜 := by
  unfold secondOrder
  rw [norm_add_sq (𝕜 := 𝕜)]
  ring

include 𝕜 in

theorem read_of_three_is_pairs (a b c : E) :
    ‖a + b + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + secondOrder a b + secondOrder a c + secondOrder b c := by
  rw [secondOrder_eq (𝕜 := 𝕜), secondOrder_eq (𝕜 := 𝕜), secondOrder_eq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜) (a + b) c,
    norm_add_sq (𝕜 := 𝕜) a b, inner_add_left, map_add]
  ring

include 𝕜 in

theorem thirdOrder_eq_zero (a b c : E) : thirdOrder a b c = 0 := by
  unfold thirdOrder
  rw [norm_add_sq (𝕜 := 𝕜) (a + b) c, norm_add_sq (𝕜 := 𝕜) a b, norm_add_sq (𝕜 := 𝕜) a c, norm_add_sq (𝕜 := 𝕜) b c,
    inner_add_left, map_add]
  ring

theorem thirdOrder_single_record (a b c : ℂ) :
    Complex.normSq (a + b + c) - Complex.normSq (a + b) - Complex.normSq (a + c) - Complex.normSq (b + c)
      + Complex.normSq a + Complex.normSq b + Complex.normSq c = 0 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

end

end RecognitionPhysics.Derivation.Quantum.OpenPosting
