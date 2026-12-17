import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# First singular homology of the circle: the object and the statement

This file names the object `H₁(S¹; ℤ)` in Mathlib's singular homology
(`circleH1Z`) and the statement that it is isomorphic to `ℤ`
(`circleH1ZIsoInt`). The statement is proved in `WindingChain`.
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions
namespace CircleHomology
namespace CircleH1Target

open CategoryTheory

/-- First singular homology of the topological circle with integer
coefficients, as an object of `ModuleCat ℤ`. -/
noncomputable abbrev circleH1Z : ModuleCat ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere 1)

/-- The statement that `H₁(S¹; ℤ)` is isomorphic to the integers. -/
def circleH1ZIsoInt : Prop :=
  Nonempty (circleH1Z ≅ ModuleCat.of ℤ ℤ)

end CircleH1Target
end CircleHomology
end ThreeDimensions
end Forcing
end RecognitionPhysics
