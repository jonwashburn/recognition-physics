import RecognitionPhysics.Derivation.ConstantsOfNature.ReadoutBlocks

/-! Partial readings of the two conditional phase entries. The public entries
are real numbers, with no extra identification of different values. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

abbrev PhaseData := MajoranaPhase → Option ℝ

/-- The phase equations apply only if the tag is Majorana. Allowed tags
are supplied separately, so an inactive field cannot establish the tag. -/
def phaseFits (N : NeutrinoNature → Prop) (v : PhaseData) (t : TaggedPhases) : Prop :=
  N t.nature ∧ ∀ (h : t.nature = .majorana) i a, v i = some a → t.phases h i = a

def fillPhases (n : NeutrinoNature) (v : PhaseData) (u : MajoranaPhase → ℝ) :
    TaggedPhases := ⟨n, fun _ i => (v i).getD (u i)⟩

theorem phase_witness {N : NeutrinoNature → Prop} {n : NeutrinoNature}
    (hn : N n) (v : PhaseData) (u : MajoranaPhase → ℝ) :
    phaseFits N v (fillPhases n v u) := by
  refine ⟨hn, fun _ i a h => ?_⟩
  simp [fillPhases, h]

theorem phase_possible (N : NeutrinoNature → Prop) (v : PhaseData) :
    (∃ t, phaseFits N v t) ↔ ∃ n, N n :=
  ⟨fun ⟨_, h⟩ => ⟨_, h.1⟩, fun ⟨_, hn⟩ => ⟨_, phase_witness hn v 0⟩⟩

theorem phase_missing {v : PhaseData} {i : MajoranaPhase} (h : v i = none)
    (u : MajoranaPhase → ℝ) : (fillPhases .majorana v u).phases rfl i = u i := by
  simp [fillPhases, h]

theorem phase_unique_iff (N : NeutrinoNature → Prop) (v : PhaseData) :
    (∃! t, phaseFits N v t) ↔ (∃! n, N n) ∧
      (N .majorana → ∀ i, ∃ a, v i = some a) := by
  constructor
  · rintro ⟨t, ht, hu⟩
    refine ⟨⟨_, ht.1, fun n hn =>
      congrArg TaggedPhases.nature (hu _ (phase_witness hn v 0))⟩, ?_⟩
    intro hn i
    cases hi : v i with
    | some a => exact ⟨a, rfl⟩
    | none =>
      have he := (hu _ (phase_witness hn v (fun _ => 0))).trans
        (hu _ (phase_witness hn v (fun _ => 1))).symm
      have hh : (v i).getD 0 = (v i).getD 1 := by
        let atPhase (s : TaggedPhases) :=
          if h : s.nature = .majorana then s.phases h i else 0
        simpa [atPhase, fillPhases] using congrArg atPhase he
      rw [hi] at hh
      exact (zero_ne_one (α := ℝ) hh).elim
  · rintro ⟨⟨n, hn, hu⟩, hm⟩
    refine ⟨_, phase_witness hn v 0, ?_⟩
    rintro ⟨k, p⟩ ⟨hk, hp⟩
    have e : k = n := hu k hk
    subst k
    have eq : p = (fun _ i => (v i).getD (0 : ℝ)) := by
      funext h i
      obtain ⟨a, ha⟩ := hm (h ▸ hn) i
      simpa only [ha, Option.getD_some] using hp h i a ha
    rw [eq]
    rfl

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
