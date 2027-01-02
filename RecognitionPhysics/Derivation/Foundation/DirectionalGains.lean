import RecognitionPhysics.Derivation.Foundation.AlternatingBrackets

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness SpatialAlternatingResponse
open scoped Matrix
noncomputable section

theorem transport_iff_commute (A : M) {R : M} (hR : IsProperRotation R) :
    Transports (postCross A) R ↔ A * R = R * A := by
  constructor
  · intro h
    have he : postCross (A * R) = postCross (R * A) := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      have p := h u v
      simp only [postCross_apply, cross_proper _ hR u v, mulVec_mulVec] at p
      exact p
    simpa only [read_postCross] using congrArg readColumns he
  · intro hc u v
    simp only [postCross_apply, cross_proper _ hR u v, mulVec_mulVec, hc]

theorem turns_iff_diagonal (A : M) : Turns (postCross A) ↔ A = diagonal A.diag := by
  constructor
  · intro t
    ext i j
    by_cases h : i = j
    · subst i
      simp
    rw [diagonal_apply_ne _ h]
    obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    have e := congrArg (fun P : M => P i j)
      ((transport_iff_commute A (halfTurn_proper i k hki.symm)).mp (t i k hki.symm))
    change (A * halfTurn i k) i j = (halfTurn i k * A) i j at e
    rw [halfTurn, mul_diagonal, diagonal_mul] at e
    simp only [halfTurnSign, Ne.symm h, hkj.symm, or_self, if_false, true_or,
      if_true, mul_one, neg_mul, one_mul] at e
    linarith
  · intro h a b hab
    apply (transport_iff_commute A (halfTurn_proper a b hab)).mpr
    rw [h, halfTurn, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _ => mul_comm _ _)

/-- Three independent real gains survive the half-turn tests. -/
theorem independent_gains (B : DirectionBracket 3) :
    ((∀ u, B u u = 0) ∧ Turns B) ↔ ∃! d : V, B = postCross (diagonal d) := by
  constructor
  · rintro ⟨b,t⟩
    obtain ⟨A,rfl,_⟩ := (alternating_coordinates B).mp b
    have eq := (turns_iff_diagonal A).mp t
    refine ⟨A.diag, congrArg postCross eq, ?_⟩
    intro d hd
    simpa only [read_postCross, diag_diagonal] using
      congrArg (fun T => (readColumns T).diag) hd.symm
  · rintro ⟨d,rfl,_⟩
    exact ⟨postCross_alternates _, (turns_iff_diagonal _).mpr (by rw [diag_diagonal])⟩

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
