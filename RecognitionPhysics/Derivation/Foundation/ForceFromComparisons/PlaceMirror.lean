import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Quaternion

theorem unit_place_inverse_is_mirror (X : ℍ[ℝ]) (h : normSq X = 1) : X⁻¹ = star X := by
  rw [Quaternion.inv_def, h, inv_one, one_smul]

theorem mirror_keeps_the_tick_and_reverses_the_directions (X : ℍ[ℝ]) :
    (star X).re = X.re ∧ (star X).imI = -X.imI ∧ (star X).imJ = -X.imJ ∧ (star X).imK = -X.imK := by
  simp

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
