import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# The linking detector

For a continuous map `f` from the circle to the `D`-sphere,
`linkingComplementH1 D f` is the first singular homology, with integer
coefficients, of the complement of the image of `f`.

`DetectsNontrivialLinking D` says that some topological embedding of the
circle in the `D`-sphere has a complement whose first singular homology is
not zero. Both are stated with Mathlib's `TopCat.sphere` and
`AlgebraicTopology.singularHomologyFunctor`.
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions

/-- First singular homology, with `ℤ` coefficients, of the complement of the
image of a circle map `f : S¹ → S^D`. -/
noncomputable def linkingComplementH1 (D : ℕ)
    (f : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D)) : ModuleCat ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of {x : TopCat.sphere.{0} D // x ∉ Set.range f})

/-- Some topologically embedded circle in the `D`-sphere has a complement
with nonzero first singular homology. -/
def DetectsNontrivialLinking (D : ℕ) : Prop :=
  ∃ f : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D),
    Topology.IsEmbedding f ∧
      ¬ CategoryTheory.Limits.IsZero (linkingComplementH1 D f)

end ThreeDimensions
end Forcing
end RecognitionPhysics
