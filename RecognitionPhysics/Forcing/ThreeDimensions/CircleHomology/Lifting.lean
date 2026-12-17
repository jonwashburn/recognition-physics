import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.Lifting
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Covering

/-!
# Lifting facts for the circle winding number

Two facts used to lift singular simplices through the covering map
`t ↦ (cos t, sin t)`:

* the standard topological simplex is a nonempty convex set, hence
  contractible and simply connected;
* two real numbers have the same image on the circle exactly when they differ
  by an integer multiple of `2π`.
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions
namespace CircleHomology
namespace CircleLifting

open Complex CircleParam CircleCovering
open scoped Real

noncomputable section

/-- The topological standard `n`-simplex (the realization domain of a singular
`(n-1)`-simplex) is contractible: it is a nonempty convex set. -/
instance stdSimplex_contractibleSpace (n : ℕ) [NeZero n] :
    ContractibleSpace (stdSimplex ℝ (Fin n)) :=
  (convex_stdSimplex ℝ (Fin n)).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin n)⟩

theorem stdSimplex_simplyConnectedSpace (n : ℕ) [NeZero n] :
    SimplyConnectedSpace (stdSimplex ℝ (Fin n)) :=
  inferInstance

/-- Two real parameters hit the same point of `TopCat.sphere 1` under the
trigonometric covering iff they have the same `Circle.exp`. -/
theorem trigCirclePoint_eq_iff_exp (a b : ℝ) :
    trigCirclePoint a = trigCirclePoint b ↔ Circle.exp a = Circle.exp b := by
  rw [← ulift_carrierCovering_eq_trig]
  simp only [Function.comp_apply, carrierCovering]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact circleHomeoCarrier.injective (Homeomorph.ulift.symm.injective h)
  · rw [h]

/-- **Fiber of the trigonometric covering.**  `trigCirclePoint a = trigCirclePoint b`
exactly when `a` and `b` differ by an integer number of full turns `2π`.  This is
the deck-transformation group `2π ℤ` of the universal cover `ℝ → S¹`. -/
theorem trigCirclePoint_eq_iff (a b : ℝ) :
    trigCirclePoint a = trigCirclePoint b ↔ ∃ m : ℤ, a = b + (m : ℝ) * (2 * Real.pi) := by
  rw [trigCirclePoint_eq_iff_exp, Circle.exp_eq_exp]

/-- The covering map of `TopCat.sphere 1`, repackaged as an
`IsCoveringMap` term for direct use with the path-lifting API. -/
theorem isCoveringMap_trig : IsCoveringMap CircleParam.trigCirclePoint :=
  isCoveringMap_trigCirclePoint

end

end CircleLifting
end CircleHomology
end ThreeDimensions
end Forcing
end RecognitionPhysics
