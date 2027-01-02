import RecognitionPhysics.Derivation.Foundation.CrossProductClassification

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

/-- All orthogonal matrices act directly on each of the three vector slots. -/
def Polar {D : ℕ} (B : DirectionBracket D) : Prop :=
  ∀ R : Matrix (Fin D) (Fin D) ℝ, R.transpose * R = 1 → Transports B R

/-- The inputs are polar. Only the output picks up the determinant. -/
def Axial {D : ℕ} (B : DirectionBracket D) : Prop :=
  ∀ R : Matrix (Fin D) (Fin D) ℝ, R.transpose * R = 1 →
    ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R.det • (R *ᵥ B u v)

theorem polar_iff_zero {D : ℕ} (B : DirectionBracket D) : Polar B ↔ B = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have a := h (-1) (by simp) u v
    simp only [neg_mulVec, one_mulVec, map_neg, LinearMap.neg_apply, neg_neg] at a
    exact neg_eq_self.mp a.symm
  · rintro rfl R _ u v
    simp

theorem axial_proper {D : ℕ} {B : DirectionBracket D} (a : Axial B) : Proper B := by
  intro R hR u v
  rw [a R hR.1, hR.2, one_smul]

theorem det_cases {D : ℕ} {R : Matrix (Fin D) (Fin D) ℝ}
    (h : R.transpose * R = 1) : R.det = 1 ∨ R.det = -1 := by
  apply sq_eq_one_iff.mp
  rw [pow_two]
  simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det h

theorem proper_axial_three {B : DirectionBracket 3} (p : Proper B) : Axial B := by
  intro R hR u v
  rcases det_cases hR with hp | hn
  · rw [p R ⟨hR,hp⟩ u v, hp, one_smul]
  · have h : IsProperRotation (-R) := by
      constructor
      · simpa only [transpose_neg, neg_mul_neg] using hR
      · rw [det_neg, hn]
        norm_num
    have a := p _ h u v
    rw [hn, neg_one_smul]
    simpa only [neg_mulVec, map_neg, LinearMap.neg_apply, neg_neg] using a

theorem axial_three_iff (B : DirectionBracket 3) :
    Axial B ↔ ∃! k : ℝ, B = k • directionBracket :=
  (show Axial B ↔ Proper B from ⟨axial_proper, proper_axial_three⟩).trans (classification B)

theorem parity_obstruction {B : DirectionBracket 3} (p : Proper B) (hs : Signal B)
    {R : M} (hR : R.transpose * R = 1) (hn : R.det = -1) : ¬ Transports B R := by
  obtain ⟨u,v,hv⟩ := hs
  intro h
  have a := proper_axial_three p R hR u v
  rw [h u v, hn, neg_one_smul] at a
  have hz := neg_eq_self.mp a.symm
  apply hv
  have b := congrArg (fun x => R.transpose *ᵥ x) hz
  simpa only [mulVec_mulVec, hR, one_mulVec, mulVec_zero] using b

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
