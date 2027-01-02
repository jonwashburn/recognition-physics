import RecognitionPhysics.Derivation.Foundation.EqualAxisGains
import RecognitionPhysics.Derivation.Foundation.OrderSensitiveBracket

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness SpatialAlternatingResponse
open scoped Matrix
noncomputable section

/-- Take only one of the two cyclic products in each component. -/
def orderedProduct : DirectionBracket 3 :=
  (LinearMap.mul ℝ V).compl₁₂ cycleAxes.mulVecLin
    (cycleAxes.mulVecLin.comp cycleAxes.mulVecLin)

theorem cycle_coordinates (u : V) : cycleAxes *ᵥ u = ![u 2, u 0, u 1] := by
  ext i
  fin_cases i <;> norm_num [cycleAxes, mulVec, dotProduct, Fin.sum_univ_succ]

theorem ordered_apply (u v : V) : orderedProduct u v =
    ![u 2 * v 1, u 0 * v 2, u 1 * v 0] := by
  change (cycleAxes *ᵥ u) * (cycleAxes *ᵥ (cycleAxes *ᵥ v)) = _
  rw [cycle_coordinates, cycle_coordinates, cycle_coordinates]
  ext i
  fin_cases i <;> rfl

theorem ordered_turns : Turns orderedProduct := by
  intro a b hab u v
  rw [ordered_apply, ordered_apply, halfTurn]
  ext i
  rw [mulVec_diagonal]
  simp only [mulVec_diagonal]
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    norm_num [halfTurnSign, Fin.ext_iff] at *

theorem ordered_cycle : Transports orderedProduct cycleAxes := by
  intro u v
  simp only [ordered_apply, cycle_coordinates]
  ext i
  fin_cases i <;> rfl

theorem ordered_sensitive : Sensitive orderedProduct := by
  refine ⟨![0,0,1],![0,1,0],?_⟩
  intro he
  have a := congrFun he 0
  norm_num [ordered_apply, Matrix.cons_val_two] at a

theorem ordered_not_alternating : orderedProduct 1 1 ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [ordered_apply] at this

theorem ordered_example :
    Turns orderedProduct ∧ Transports orderedProduct cycleAxes ∧
      Sensitive orderedProduct ∧ ¬ Proper orderedProduct := by
  refine ⟨ordered_turns, ordered_cycle, ordered_sensitive, ?_⟩
  exact fun p => ordered_not_alternating (forced_alternating (by decide) p 1)

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
