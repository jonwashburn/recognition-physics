import RecognitionPhysics.Derivation.Constants.RecognitionCostRoots
import RecognitionPhysics.Foundation.GoldenScaling

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open RecognitionPhysics.Foundation.GoldenScaling

variable {H : Type*} [AddCommGroup H]

/-- An explicit comparison premise on signed additive readings.
Only the implication from the cost reading to the native reading is required. -/
def Preserves (L M : H →+ ℝ) : Prop := ∀ x, 0 < L x → 0 < M x

/-- Select the reading of one reference element. -/
def rescale (L : H →+ ℝ) (e : H) (w : ℝ) : H →+ ℝ where
  toFun x := (w / L e) * L x
  map_zero' := by simp
  map_add' := by intro x y; rw [map_add, mul_add]

theorem reference {L : H →+ ℝ} {e : H} (he : 0 < L e) (w : ℝ) :
    rescale L e w e = w := div_mul_cancel₀ _ (ne_of_gt he)

theorem preserves_rescale {L : H →+ ℝ} {e : H} (he : 0 < L e)
    {w : ℝ} (hw : 0 < w) : Preserves L (rescale L e w) :=
  fun _ hx => mul_pos (div_pos hw he) hx

theorem unique_readout {L : H →+ ℝ} {e : H} (he : 0 < L e)
    {w : ℝ} (hw : 0 < w) :
    ∃! M : H →+ ℝ, Preserves L M ∧ M e = w := by
  refine ⟨rescale L e w, ⟨preserves_rescale he hw, reference he w⟩, ?_⟩
  rintro M ⟨hm, h⟩
  ext x
  exact (scalar_of_positive L M e he hm x).trans (by rw [h]; rfl)

/-- Relative gravity factors can be identified without fixing a unit. -/
theorem relative_squares {L M : H →+ ℝ} {e : H} (he : 0 < L e)
    (hm : Preserves L M) (x : H) :
    (M x / M e) ^ 2 = (L x / L e) ^ 2 := by
  rw [ratio_eq_of_positive L M e he hm x]

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
