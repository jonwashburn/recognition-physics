import RecognitionPhysics.Derivation.Foundation.PolarAndAxial
import RecognitionPhysics.Derivation.Foundation.SpatialOrientationMemory

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness SpatialOrientationMemory
open scoped Matrix
noncomputable section

/-- Extend just the three encoded coordinate axes linearly. -/
def encodedFrame (P : PointingMemory 3) : M :=
  fun i j => P.encode (frame 3 j) i

theorem encoded_orthogonal (P : PointingMemory 3) :
    (encodedFrame P).transpose * encodedFrame P = 1 := by
  ext i j
  change P.encode (frame 3 i) ⬝ᵥ P.encode (frame 3 j) = (1 : M) i j
  by_cases h : i = j
  · subst j
    rw [one_apply_eq]
    exact P.unit _ (frame_unit _ _)
  rw [one_apply_ne h]
  exact frame_images_orthogonal P (by decide) i j h

theorem encoded_det (P : PointingMemory 3) :
    (encodedFrame P).det = 1 ∨ (encodedFrame P).det = -1 :=
  det_cases (encoded_orthogonal P)

/-- A global reversal preserves all recorded dot products. -/
def reverseMemory (P : PointingMemory 3) : PointingMemory 3 where
  encode x := -P.encode x
  unit x hx := by
    change (-P.encode x) ⬝ᵥ (-P.encode x) = 1
    rw [neg_dotProduct, dotProduct_neg, neg_neg]
    exact P.unit x hx
  antipode x hx := by rw [P.antipode _ hx]
  covariance R hR x y hx hy := by
    simp only [neg_dotProduct, dotProduct_neg, neg_neg]
    exact P.covariance R hR x y hx hy
  settings := P.settings
  setting_unit := P.setting_unit
  tomography := by
    let A : M := fun i j => P.encode (P.settings j) i
    change (-A).det ≠ 0
    rw [det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) P.tomography

theorem reverse_dot (P : PointingMemory 3) (x y : V) :
    (reverseMemory P).encode x ⬝ᵥ (reverseMemory P).encode y =
      P.encode x ⬝ᵥ P.encode y := by
  simp only [reverseMemory, neg_dotProduct, dotProduct_neg, neg_neg]

theorem reverse_det (P : PointingMemory 3) :
    (encodedFrame (reverseMemory P)).det = -(encodedFrame P).det := by
  change (-(encodedFrame P)).det = _
  rw [det_neg]
  norm_num

/-- Cross product in the encoded orthonormal frame, transported back. -/
theorem encoded_cross (P : PointingMemory 3) (u v : V) :
    (encodedFrame P).transpose *ᵥ directionBracket (encodedFrame P *ᵥ u)
      (encodedFrame P *ᵥ v) = (encodedFrame P).det • directionBracket u v := by
  have e := encoded_orthogonal P
  rw [proper_axial_three cross_proper _ e u v, mulVec_smul, mulVec_mulVec, e, one_mulVec]

theorem orientation_undetermined (P : PointingMemory 3) :
    ∃ Q : PointingMemory 3, Q.settings = P.settings ∧
      (∀ x y, Q.encode x ⬝ᵥ Q.encode y = P.encode x ⬝ᵥ P.encode y) ∧
      (encodedFrame Q).det = -(encodedFrame P).det ∧
      (encodedFrame Q).det ≠ (encodedFrame P).det := by
  refine ⟨reverseMemory P, rfl, reverse_dot P, reverse_det P, ?_⟩
  rw [reverse_det]
  rcases encoded_det P with h | h <;> rw [h] <;> norm_num

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
