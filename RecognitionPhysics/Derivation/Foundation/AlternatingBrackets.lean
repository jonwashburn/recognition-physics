import RecognitionPhysics.Derivation.Foundation.CrossProductClassification

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

/-- The three cyclic frame values determine an alternating bilinear map. -/
theorem alternating_ext {B C : DirectionBracket 3} (b : ∀ u, B u u = 0)
    (c : ∀ u, C u u = 0)
    (p : B (frame 3 0) (frame 3 1) = C (frame 3 0) (frame 3 1))
    (q : B (frame 3 1) (frame 3 2) = C (frame 3 1) (frame 3 2))
    (r : B (frame 3 2) (frame 3 0) = C (frame 3 2) (frame 3 0)) : B = C := by
  have swap (u v) (h : B u v = C u v) : B v u = C v u := by
    have a := b (u+v)
    have d := c (u+v)
    simp only [map_add, LinearMap.add_apply, b, c, h, zero_add, add_zero, add_eq_zero_iff_neg_eq] at a d
    exact neg_injective (a.trans d.symm)
  have reverseP := swap _ _ p
  have reverseQ := swap _ _ q
  have reverseR := swap _ _ r
  apply (frame 3).ext
  intro i
  apply (frame 3).ext
  intro j
  fin_cases i <;> fin_cases j <;> first | assumption | exact (b _).trans (c _).symm

theorem cyclic_cross_frame :
    directionBracket (frame 3 1) (frame 3 2) = frame 3 0 ∧
    directionBracket (frame 3 2) (frame 3 0) = frame 3 1 := by
  obtain ⟨a,b,d⟩ := cycle_frame
  have step := cross_proper _ cycle_proper
  have p := step (frame 3 0) (frame 3 1)
  rw [a,b,cross_frame,d] at p
  have q := step (frame 3 1) (frame 3 2)
  rw [b,d,p,a] at q
  exact ⟨p,q⟩

/-- A general linear map is applied to the ordinary cross product. -/
def postCross (A : M) : DirectionBracket 3 :=
  LinearMap.compr₂ directionBracket A.mulVecLin

theorem postCross_apply (A : M) (u v : V) :
    postCross A u v = A *ᵥ directionBracket u v := rfl

theorem postCross_alternates (A : M) (u : V) : postCross A u u = 0 := by
  rw [postCross_apply, directionBracket_alternating, mulVec_zero]

/-- Fix a basis and store the output of each cyclic pair in a column. -/
def readColumns (B : DirectionBracket 3) : M := fun i =>
  ![B (frame 3 1) (frame 3 2) i, B (frame 3 2) (frame 3 0) i, B (frame 3 0) (frame 3 1) i]

theorem frame_column (A : M) (i j : Fin 3) : (A *ᵥ frame 3 j) i = A i j := by
  simp [frame, Pi.basisFun_apply, mulVec_single]

theorem read_postCross (A : M) : readColumns (postCross A) = A := by
  ext i j
  fin_cases j <;> simp [-directionBracket_apply, readColumns, postCross_apply, cyclic_cross_frame.1,
    cyclic_cross_frame.2, cross_frame, frame_column]

theorem alternating_coordinates (B : DirectionBracket 3) :
    (∀ u, B u u = 0) ↔ ∃! A : M, B = postCross A := by
  constructor
  · intro b
    refine ⟨readColumns B, ?_, ?_⟩
    · apply alternating_ext b (postCross_alternates _)
      all_goals
        ext i
        simp [-directionBracket_apply, postCross_apply, cyclic_cross_frame.1, cyclic_cross_frame.2,
          cross_frame, frame_column, readColumns]
    · intro A h
      rw [h,read_postCross]
  · rintro ⟨A,rfl,_⟩
    exact postCross_alternates A

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
