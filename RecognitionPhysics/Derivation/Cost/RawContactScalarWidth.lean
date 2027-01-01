import RecognitionPhysics.Cost.RawContactTail

noncomputable section
namespace RecognitionPhysics.Derivation.Cost.RawContactScalarWidth

open RecognitionPhysics.Cost.RawContactTail
set_option autoImplicit false

theorem rawF_linear_lower (s : ℝ) : s + 1 / 2 ≤ rawF s := by
  have he := rawF_shift_identity s
  have hp := rawF_nonneg (-s - 1)
  linarith

theorem centered_rawF_exceeds (c B : ℝ) :
    ∃ s : ℝ, B < rawF s - c := by
  refine ⟨B + c + 1, ?_⟩
  linarith [rawF_linear_lower (B + c + 1)]

end RecognitionPhysics.Derivation.Cost.RawContactScalarWidth
