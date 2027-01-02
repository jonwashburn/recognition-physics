import RecognitionPhysics.Derivation.Foundation.ExceptionalDirections

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

/-- A single pair changes the output when its order is reversed. -/
def Sensitive {D : ℕ} (B : DirectionBracket D) : Prop :=
  ∃ u v, B u v ≠ B v u

theorem sensitive_signal {D : ℕ} {B : DirectionBracket D} (s : Sensitive B) : Signal B := by
  obtain ⟨u,v,h⟩ := s
  apply (signal_iff B).mpr
  rintro rfl
  exact h rfl

theorem one_symmetric (B : DirectionBracket 1) (u v : Direction 1) : B u v = B v u := by
  have e (x : Direction 1) : x = x 0 • (1 : Direction 1) := by
    ext i
    fin_cases i
    simp
  conv_lhs => rw [e u, e v]
  conv_rhs => rw [e u, e v]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

theorem sensitive_dimension {D : ℕ} {B : DirectionBracket D}
    (t : Turns B) (s : Sensitive B) : D = 3 := by
  rcases dimension_cases t (sensitive_signal s) with h | h
  · subst D
    obtain ⟨u,v,p⟩ := s
    exact (p (one_symmetric B u v)).elim
  · exact h

theorem alternating_sensitive {D : ℕ} {B : DirectionBracket D} (b : ∀ u, B u u = 0)
    (h : Signal B) : Sensitive B := by
  obtain ⟨u,v,hv⟩ := h
  refine ⟨u,v,?_⟩
  intro e
  have z := b (u+v)
  simp only [map_add, LinearMap.add_apply, b, e, zero_add, add_zero, add_eq_zero_iff_neg_eq] at z
  exact hv (e.trans (neg_eq_self.mp z))

theorem sensitive_iff_three {D : ℕ} {B : DirectionBracket D} (p : Proper B)
    (h : Signal B) : Sensitive B ↔ D = 3 := by
  refine ⟨sensitive_dimension (proper_turns p), ?_⟩
  intro hD
  subst D
  exact alternating_sensitive (forced_alternating (by decide) p) h

theorem sensitive_turns_exist (D : ℕ) :
    (∃ B : DirectionBracket D, Turns B ∧ Sensitive B) ↔ D = 3 := by
  constructor
  · rintro ⟨B,t,s⟩
    exact sensitive_dimension t s
  · rintro rfl
    exact ⟨directionBracket, proper_turns cross_proper,
      alternating_sensitive directionBracket_alternating directionBracket_nonzero⟩

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
