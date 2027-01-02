import RecognitionPhysics.Derivation.Foundation.HalfTurnDimensions
import RecognitionPhysics.Derivation.Foundation.SpatialCrossProductWitness

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

/-- A quarter turn about the last coordinate axis. -/
def spin : M := !![0,-1,0;1,0,0;0,0,1]

/-- Cyclic permutation of the coordinate axes. -/
def cycleAxes : M := !![0,0,1;1,0,0;0,1,0]

theorem spin_proper : IsProperRotation spin := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [spin, Matrix.mul_apply, Fin.sum_univ_succ]
  · norm_num [spin, det_fin_three, Matrix.cons_val_two]

theorem cycle_proper : IsProperRotation cycleAxes := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cycleAxes, Matrix.mul_apply, Fin.sum_univ_succ]
  · norm_num [cycleAxes, det_fin_three, Matrix.cons_val_two]

theorem spin_frame :
    spin *ᵥ frame 3 0 = frame 3 1 ∧
    spin *ᵥ frame 3 1 = -frame 3 0 ∧
    spin *ᵥ frame 3 2 = frame 3 2 := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [spin, frame, Pi.basisFun_apply, Pi.single_apply, Matrix.mulVec_single, Matrix.cons_val_two, Fin.ext_iff]

theorem cycle_frame :
    cycleAxes *ᵥ frame 3 0 = frame 3 1 ∧
    cycleAxes *ᵥ frame 3 1 = frame 3 2 ∧
    cycleAxes *ᵥ frame 3 2 = frame 3 0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [cycleAxes, frame, Pi.basisFun_apply, Pi.single_apply, Matrix.mulVec_single, Matrix.cons_val_two, Fin.ext_iff]

theorem spin_square_fixed (u : V) (hu : spin *ᵥ (spin *ᵥ u) = u) :
    u = u 2 • frame 3 2 := by
  have a := congrFun hu 0
  have b := congrFun hu 1
  norm_num [spin, mulVec, dotProduct, Fin.sum_univ_succ] at a b
  ext i
  fin_cases i <;> norm_num [frame, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff] <;> first | rfl | linarith

theorem cross_frame : directionBracket (frame 3 0) (frame 3 1) = frame 3 2 := by
  ext i
  fin_cases i <;>
    norm_num [directionBracket, cross_apply, frame, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff]

theorem cross_proper : Proper directionBracket := by
  intro R hR u v
  exact crossProduct_proper R hR.1 hR.2 u v

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
