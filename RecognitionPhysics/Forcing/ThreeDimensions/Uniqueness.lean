import RecognitionPhysics.Forcing.ThreeDimensions.ArcComplement

/-!
# Linking is detected only in dimension three

`linking_forces_three`: if some topologically embedded circle in the
`D`-sphere has a complement with nonzero first singular homology, then
`D = 3`. Nothing is assumed beyond the statement itself.

The cases are:

* `D = 0` and `D = 1`: `not_detects_zero` and `not_detects_one`
  (`LowDim.lean`);
* `D = 2` and `D ≥ 4`: the Mayer-Vietoris reduction of circle complements to
  arc complements (`HighDim.not_detects_of_arcAcyclic`), together with the
  vanishing of `H₁` for arc complements
  (`ArcComplement.arcComplementsAcyclic`).
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions

/-- **Linking forces dimension three.** If some embedded circle in the
`D`-sphere has a complement with nonzero first singular homology, then
`D = 3`. -/
theorem linking_forces_three (D : ℕ) : DetectsNontrivialLinking D → D = 3 :=
  HighDim.forces_D3_of_arcAcyclic
    (fun D _ _ => ArcComplement.arcComplementsAcyclic D) D

/-- For `D ≠ 3`, no embedded circle in the `D`-sphere has a complement with
nonzero first singular homology. -/
theorem not_detects_of_ne_three (D : ℕ) (hD : D ≠ 3) :
    ¬ DetectsNontrivialLinking D :=
  fun hdet => hD (linking_forces_three D hdet)

end ThreeDimensions
end Forcing
end RecognitionPhysics
