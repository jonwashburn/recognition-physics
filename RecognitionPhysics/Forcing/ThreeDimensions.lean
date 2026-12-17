import RecognitionPhysics.Forcing.ThreeDimensions.Detector
import RecognitionPhysics.Forcing.ThreeDimensions.LowDim
import RecognitionPhysics.Forcing.ThreeDimensions.Unknot
import RecognitionPhysics.Forcing.ThreeDimensions.Uniqueness
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Main

/-!
# Three dimensions from linking

Two disjoint closed curves can be linked in three dimensions and in no other.
This module states that fact in Mathlib's singular homology and proves it.

`DetectsNontrivialLinking D` says that some topologically embedded circle in
the `D`-sphere has a complement whose first singular homology, with integer
coefficients, is not zero. A second closed curve in that complement can then
wind around the first in a way that homology records.

## Results

* `linking_iff_three`: `DetectsNontrivialLinking D ↔ D = 3`, with no premises.
* `existsUnique_linking_dimension`: exactly one dimension detects linking.

## How the two directions are proved

* **Only in dimension three** (`linking_forces_three`). Dimensions `0` and `1`
  are handled directly (`not_detects_zero`, `not_detects_one`). Dimension `2`
  and every dimension from `4` up follow from a Mayer-Vietoris reduction of
  circle complements to arc complements, whose first homology vanishes.
* **In dimension three** (`detects_three`). The flat unknot
  `(x₀, x₁) ↦ (x₀, x₁, 0, 0)` in the three-sphere has a complement that
  retracts onto the circle `(0, 0, z₀, z₁)`. So `H₁(S¹; ℤ)` is a retract of
  the first homology of the complement, and `H₁(S¹; ℤ) ≅ ℤ`
  (`CircleHomology.circle_H1_iso_int`) is not zero.
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions

/-- **Linking is detected in dimension three.** The flat unknot in the
three-sphere has a complement with nonzero first singular homology. -/
theorem detects_three : DetectsNontrivialLinking 3 :=
  detects_three_of_circleH1 CircleHomology.circle_H1_iso_int

/-- **Linking is detected exactly in dimension three.** Some embedded circle
in the `D`-sphere has a complement with nonzero first singular homology if
and only if `D = 3`. -/
theorem linking_iff_three (D : ℕ) : DetectsNontrivialLinking D ↔ D = 3 := by
  constructor
  · exact linking_forces_three D
  · rintro rfl
    exact detects_three

/-- Exactly one dimension detects linking. -/
theorem existsUnique_linking_dimension : ∃! D : ℕ, DetectsNontrivialLinking D :=
  ⟨3, detects_three, fun D hD => linking_forces_three D hD⟩

end ThreeDimensions
end Forcing
end RecognitionPhysics
