import RecognitionPhysics.Derivation.Foundation.BracketReconstruction

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

theorem scaled_cross_proper (k : ℝ) : Proper (k • directionBracket) := by
  intro R hR u v
  simp only [LinearMap.smul_apply, cross_proper R hR u v, mulVec_smul]

theorem scaled_cross_entry (k : ℝ) : entry (k • directionBracket) 0 1 2 = k := by
  unfold entry
  rw [LinearMap.smul_apply, LinearMap.smul_apply, cross_frame]
  simp [frame, Pi.basisFun_apply]

theorem from_two_rotations {B : DirectionBracket 3} (s : Transports B spin)
    (c : Transports B cycleAxes) : B = entry B 0 1 2 • directionBracket := by
  let C := entry B 0 1 2 • directionBracket
  have hC : Proper C := scaled_cross_proper _
  have aux {R : M} (hr : IsProperRotation R) (h : Transports B R) : Transports (B - C) R := by
    intro u v
    simp only [LinearMap.sub_apply, h u v, hC R hr u v, mulVec_sub]
  show B = C
  apply sub_eq_zero.mp
  apply spin_cycle_independent (aux spin_proper s) (aux cycle_proper c)
  change entry B 0 1 2 - entry C 0 1 2 = 0
  exact sub_eq_zero.mpr (scaled_cross_entry _).symm

theorem two_rotations_iff (B : DirectionBracket 3) :
    Proper B ↔ Transports B spin ∧ Transports B cycleAxes := by
  constructor
  · exact fun h => ⟨h _ spin_proper, h _ cycle_proper⟩
  · rintro ⟨s,c⟩
    rw [from_two_rotations s c]
    exact scaled_cross_proper _

theorem classification (B : DirectionBracket 3) :
    Proper B ↔ ∃! k : ℝ, B = k • directionBracket := by
  constructor
  · intro h
    refine ⟨_, from_two_rotations (h _ spin_proper) (h _ cycle_proper), ?_⟩
    intro k hk
    rw [hk, scaled_cross_entry]
  · rintro ⟨k,rfl,_⟩
    exact scaled_cross_proper k

theorem scaled_cross_signal (k : ℝ) : Signal (k • directionBracket) ↔ k ≠ 0 := by
  rw [signal_iff, smul_ne_zero_iff]
  exact and_iff_left ((signal_iff _).mp directionBracket_nonzero)

theorem forced_alternating {D : ℕ} (hD : 2 ≤ D) {B : DirectionBracket D}
    (h : Proper B) : ∀ u, B u u = 0 := by
  by_cases hs : Signal B
  · have hd := turns_force_three hD (proper_turns h) hs
    subst D
    obtain ⟨k,rfl,_⟩ := (classification B).mp h
    intro u
    simp only [LinearMap.smul_apply, directionBracket_alternating, smul_zero]
  · rw [signal_iff, not_not] at hs
    subst B
    intro u
    rfl

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
