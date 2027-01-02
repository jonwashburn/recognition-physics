import RecognitionPhysics.Derivation.Foundation.DirectionalGains

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness
open scoped Matrix
noncomputable section

theorem uniform_output (d : V) (h : ∀ i, d i = d 0) :
    postCross (diagonal d) = d 0 • directionBracket := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  ext i
  rw [postCross_apply, mulVec_diagonal, h i]
  rfl

theorem cycle_iff_equal (d : V) :
    Transports (postCross (diagonal d)) cycleAxes ↔ ∀ i, d i = d 0 := by
  constructor
  · intro c
    have m := (transport_iff_commute _ cycle_proper).mp c
    have a := congrArg (fun P : M => P 1 0) m
    have b := congrArg (fun P : M => P 2 1) m
    simp only [diagonal_mul, mul_diagonal] at a b
    norm_num [cycleAxes, Matrix.cons_val_two] at a b
    intro i
    fin_cases i
    · rfl
    · exact a
    · exact b.trans a
  · intro h
    rw [uniform_output d h]
    exact scaled_cross_proper _ _ cycle_proper

theorem alternating_test (B : DirectionBracket 3) :
    Proper B ↔ (∀ u, B u u = 0) ∧ Turns B ∧ Transports B cycleAxes := by
  constructor
  · exact fun p => ⟨forced_alternating (by decide) p, proper_turns p, p _ cycle_proper⟩
  · rintro ⟨b,t,c⟩
    obtain ⟨d,rfl,_⟩ := (independent_gains B).mp ⟨b,t⟩
    rw [uniform_output d ((cycle_iff_equal d).mp c)]
    exact scaled_cross_proper _

theorem alternating_half_turn_example :
    ∃ B : DirectionBracket 3, Signal B ∧ (∀ u, B u u = 0) ∧ Turns B ∧
      Transports B spin ∧ ¬ Transports B cycleAxes ∧ ¬ Proper B := by
  let d : V := ![1,1,2]
  let B := postCross (diagonal d)
  have t : Turns B := (turns_iff_diagonal _).mpr (by rw [diag_diagonal])
  have c : ¬ Transports B cycleAxes := by
    intro h
    have hc := (cycle_iff_equal d).mp h 2
    norm_num [d, Matrix.cons_val_two] at hc
  have s : Transports B spin := by
    apply (transport_iff_commute _ spin_proper).mpr
    ext i j
    rw [diagonal_mul, mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [d, spin]
  have np : ¬ Proper B := fun p => c (p _ cycle_proper)
  have hs : Signal B := by
    apply (signal_iff B).mpr
    intro hz
    apply np
    rw [hz]
    intro R _ u v
    simp
  exact ⟨B, hs, postCross_alternates _, t, s, c, np⟩

theorem cyclic_example :
    ∃ B : DirectionBracket 3, Signal B ∧ (∀ u, B u u = 0) ∧
      Transports B cycleAxes ∧ ¬ Turns B ∧ ¬ Transports B spin := by
  let B := postCross cycleAxes
  have c : Transports B cycleAxes := (transport_iff_commute _ cycle_proper).mpr rfl
  have nt : ¬ Turns B := by
    intro h
    have e := congrArg (fun P : M => P 1 0) ((turns_iff_diagonal _).mp h)
    norm_num [cycleAxes, diagonal_apply] at e
  have ns : ¬ Transports B spin :=
    fun s => nt (proper_turns ((two_rotations_iff B).mpr ⟨s,c⟩))
  have hs : Signal B := by
    apply (signal_iff B).mpr
    intro hz
    apply ns
    rw [hz]
    intro u v
    simp
  exact ⟨B, hs, postCross_alternates _, c, nt, ns⟩

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
