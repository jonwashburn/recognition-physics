import RecognitionPhysics.Derivation.Foundation.SpatialRotationBracket

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialAlternatingResponse
open scoped Matrix
noncomputable section

/-- Inputs and output carry the same matrix action. -/
def Transports {D : ℕ} (B : DirectionBracket D) (R : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ B u v

def Proper {D : ℕ} (B : DirectionBracket D) : Prop :=
  ∀ R, IsProperRotation R → Transports B R

def Turns {D : ℕ} (B : DirectionBracket D) : Prop :=
  ∀ a b : Fin D, a ≠ b → Transports B (halfTurn a b)

def Signal {D : ℕ} (B : DirectionBracket D) : Prop :=
  ∃ u v, B u v ≠ 0

theorem proper_turns {D : ℕ} {B : DirectionBracket D} (h : Proper B) :
    Turns B := fun a b hab => h _ (halfTurn_proper a b hab)

theorem signal_iff {D : ℕ} (B : DirectionBracket D) : Signal B ↔ B ≠ 0 := by
  constructor
  · rintro ⟨u,v,h⟩ rfl
    exact h rfl
  · intro h
    by_contra hn
    unfold Signal at hn
    push_neg at hn
    exact h (LinearMap.ext fun u => LinearMap.ext fun v => hn u v)

/-- Use the coordinate dual of the output. No invariant pairing is supplied. -/
def entry {D : ℕ} (B : DirectionBracket D) (i j k : Fin D) : ℝ :=
  B (frame D i) (frame D j) k

theorem signal_entries {D : ℕ} {B : DirectionBracket D} (hs : Signal B) :
    ∃ i j k, entry B i j k ≠ 0 := by
  by_contra h
  push_neg at h
  apply (signal_iff B).mp hs
  apply (frame D).ext
  intro i
  apply (frame D).ext
  intro j
  exact funext (h i j)

theorem turn_entries {D : ℕ} {B : DirectionBracket D} (h : Turns B) :
    HalfTurnInvariant (entry B) := by
  intro a b hab i j k
  have e := congrFun (h a b hab (frame D i) (frame D j)) k
  rw [halfTurn_frame, halfTurn_frame, map_smul, map_smul, LinearMap.smul_apply,
      halfTurn, mulVec_diagonal] at e
  simp only [Pi.smul_apply, smul_eq_mul] at e
  have sq : halfTurnSign a b k * halfTurnSign a b k = 1 := by
    unfold halfTurnSign
    split <;> norm_num
  unfold entry
  linear_combination -halfTurnSign a b k * e - B (frame D i) (frame D j) k * sq

theorem turns_force_three {D : ℕ} (hD : 2 ≤ D) {B : DirectionBracket D}
    (h : Turns B) (hs : Signal B) : D = 3 := by
  have ht := turn_entries h
  apply nonzero_response_forces_three (entry B) _ ht (signal_entries hs)
  intro i k
  haveI : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  obtain ⟨j,hj⟩ := exists_ne k
  have e := ht k j hj.symm i i k
  have sq : halfTurnSign k j i * halfTurnSign k j i = 1 := by
    unfold halfTurnSign
    split <;> norm_num
  rw [sq, show halfTurnSign k j k = -1 by simp [halfTurnSign]] at e
  linarith

theorem dimension_cases {D : ℕ} {B : DirectionBracket D} (h : Turns B)
    (hs : Signal B) : D = 1 ∨ D = 3 := by
  obtain ⟨i,_,_,_⟩ := signal_entries hs
  rcases Nat.eq_or_lt_of_le (show 1 ≤ D by have := i.isLt; omega) with e | e
  · exact Or.inl e.symm
  · exact Or.inr (turns_force_three e h hs)

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
