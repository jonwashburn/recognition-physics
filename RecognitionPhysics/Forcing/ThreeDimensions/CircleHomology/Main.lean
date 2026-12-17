import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.WindingChain

/-!
# The first singular homology of the circle is the integers

The headline of this directory, stated directly on Mathlib's singular homology
functor: `H₁(S¹; ℤ) ≅ ℤ`, with no assumptions.

The proof has two halves. The winding number of a singular `1`-cycle is an
integer and vanishes on boundaries, which gives a map from `H₁(S¹; ℤ)` to `ℤ`
that sends the once-around loop to `1`. Conversely, every singular `1`-cycle
of winding number zero is a boundary, so that map is injective.
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions
namespace CircleHomology

/-- **The first singular homology of the circle with integer coefficients is
the integers.** Stated on Mathlib's `singularHomologyFunctor` and the
`TopCat` circle. -/
theorem circle_H1_iso_int :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} 1)) ≅ ModuleCat.of ℤ ℤ) :=
  CircleWindingChain.circleH1ZIsoInt_holds

end CircleHomology
end ThreeDimensions
end Forcing
end RecognitionPhysics
