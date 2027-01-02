import RecognitionPhysics.Derivation.Foundation.TwoSpatialRotations

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

theorem spin_pair {B : DirectionBracket 3} (s : Transports B spin) :
    B (frame 3 0) (frame 3 1) = entry B 0 1 2 • frame 3 2 := by
  obtain ⟨a,b,_⟩ := spin_frame
  apply spin_square_fixed
  rw [← s, ← s, a, b, mulVec_neg, a, map_neg, map_neg, LinearMap.neg_apply, neg_neg]

theorem spin_diagonal {B : DirectionBracket 3} (s : Transports B spin)
    (c : Transports B cycleAxes) : B (frame 3 0) (frame 3 0) = 0 := by
  obtain ⟨a,b,d⟩ := spin_frame
  have hu : spin *ᵥ B (frame 3 2) (frame 3 2) = B (frame 3 2) (frame 3 2) := by
    rw [← s, d]
  have hv := spin_square_fixed _ (by rw [hu,hu] :
    spin *ᵥ (spin *ᵥ B (frame 3 2) (frame 3 2)) = B (frame 3 2) (frame 3 2))
  have hw : B (frame 3 0) (frame 3 0) = entry B 2 2 2 • frame 3 0 := by
    have h := c (frame 3 2) (frame 3 2)
    rw [cycle_frame.2.2, hv, mulVec_smul, cycle_frame.2.2] at h
    exact h
  have hr : spin *ᵥ (spin *ᵥ B (frame 3 0) (frame 3 0)) = B (frame 3 0) (frame 3 0) := by
    rw [← s, ← s, a, b, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  rw [hw, mulVec_smul, a, mulVec_smul, b, smul_neg] at hr
  rw [hw]
  exact neg_eq_self.mp hr

theorem spin_cycle_independent {B : DirectionBracket 3} (s : Transports B spin)
    (c : Transports B cycleAxes) (hz : entry B 0 1 2 = 0) : B = 0 := by
  have d00 := spin_diagonal s c
  have d01 := spin_pair s
  rw [hz,zero_smul] at d01
  have d10 := s (frame 3 0) (frame 3 1)
  rw [spin_frame.1, spin_frame.2.1, map_neg, d01, mulVec_zero, neg_eq_zero] at d10
  have step (i j : Fin 3) (e : B (frame 3 i) (frame 3 j) = 0) :
      B (cycleAxes *ᵥ frame 3 i) (cycleAxes *ᵥ frame 3 j) = 0 := by
    rw [c, e, mulVec_zero]
  obtain ⟨a,b,d⟩ := cycle_frame
  have d11 := step _ _ d00
  have d12 := step _ _ d01
  have d21 := step _ _ d10
  rw [a] at d11
  rw [a,b] at d12
  rw [a,b] at d21
  have d22 := step _ _ d11
  have d20 := step _ _ d12
  have d02 := step _ _ d21
  rw [b] at d22
  rw [b,d] at d20
  rw [b,d] at d02
  apply (frame 3).ext
  intro i
  apply (frame 3).ext
  intro j
  change B (frame 3 i) (frame 3 j) = 0
  fin_cases i <;> fin_cases j <;> assumption

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
