import RecognitionPhysics.Derivation.Quantum.QubitErasure

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section


variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq O]
  {K : A → Matrix O (Fin 2) ℂ} {F : Bool → Matrix O O ℂ}
  {available : Bool → Set (Matrix O O ℂ)} {a c s : Bool → ℝ}

/-- Full-access optimal effects for the two public tests. -/
def Maxima (K : A → Matrix O (Fin 2) ℂ) (F : Bool → Matrix O O ℂ) : Prop :=
  ∀ j, IsBinaryEffect (F j) ∧ ∀ G, IsBinaryEffect G →
    guessingSuccess K (readout j) (other j) G ≤ guessingSuccess K (readout j) (other j) (F j)

theorem maxima_exist (K : A → Matrix O (Fin 2) ℂ) :
    ∃ F, Maxima K F := by
  exact Classical.skolem.mp fun j => exists_maximizing_effect K (readout j) (other j)

/-- Sum of the advantages over random guessing. For optimal effects it
equals one minus the deficit with all effects available. -/
def signal (K : A → Matrix O (Fin 2) ℂ) (F : Bool → Matrix O O ℂ) : ℝ :=
  guessingSuccess K (readout true) (other true) (F true) +
  guessingSuccess K (readout false) (other false) (F false) - 1

theorem complement_score (hk : KrausTracePreserving K) (j : Bool) (G : Matrix O O ℂ) :
    guessingSuccess K (readout j) (other j) (1-G) =
      1 - guessingSuccess K (readout j) (other j) G := by
  rw [guessingSuccess, guessingSuccess, effectProbability_complement _ hk (readout_density j).2,
    effectProbability_complement _ hk (other_density j).2,
    effectProbability_complement _ hk (other_density j).2]
  ring

theorem maxima_data (hF : Maxima K F) :
    ScoreData K qubitTests (fun _ => Set.univ) (fun _ => 0) (fun _ => 1)
      (fun j => guessingSuccess K (readout j) (other j) (F j)) := by
  intro j
  refine ⟨one_ne_zero, IsGreatest.isLUB ?_⟩
  change IsGreatest (orientedScores Set.univ 0 1 K (projectorState (readout j))
    (projectorState (other j))) _
  simp only [projectorState, (readout_density j).2, (other_density j).2, inv_one, one_smul]
  refine ⟨⟨F j, Set.mem_univ _, (hF j).1, ?_⟩, ?_⟩
  · rw [orientedScore_eq, abs_one, one_mul]
  · rintro _ ⟨G, _, hg, rfl⟩
    rw [orientedScore_eq, abs_one, one_mul]
    exact (hF j).2 G hg

/-- An empty available set, or one with no binary effect, cannot have
the stipulated real score supremum. -/
theorem available_effect (hd : ScoreData K qubitTests available a c s) (j : Bool) :
    ∃ G ∈ available j, IsBinaryEffect G := by
  obtain ⟨_, G, hg, he, _⟩ := (hd j).2.nonempty
  exact ⟨G, hg, he⟩

theorem score_le (hF : Maxima K F) (hd : ScoreData K qubitTests available a c s) (j : Bool) :
    s j / |c j| ≤ guessingSuccess K (readout j) (other j) (F j) := by
  obtain ⟨G, hg, hu⟩ := compare_score K hd j 1
  simpa only [one_mul] using hu.trans (mul_le_mul_of_nonneg_left ((hF j).2 G hg) zero_le_one)

theorem score_ge (hk : KrausTracePreserving K) (hF : Maxima K F)
    (hd : ScoreData K qubitTests available a c s) (j : Bool) :
    1 - guessingSuccess K (readout j) (other j) (F j) ≤ s j / |c j| := by
  obtain ⟨G, hg, hl⟩ := compare_score K hd j (-1)
  have hu := (hF j).2 (1-G) ⟨hg.2, by simpa using hg.1⟩
  rw [complement_score hk] at hu
  linarith only [hu, hl]

theorem restricted_signal (hk : KrausTracePreserving K) (hF : Maxima K F)
    (hd : ScoreData K qubitTests available a c s) :
    |1 - ∑ j, (1 - s j / |c j|)| ≤ signal K F := by
  rw [Fintype.sum_bool, abs_le, signal]
  constructor
  · linarith only [score_ge hk hF hd true, score_ge hk hF hd false]
  · linarith only [score_le hF hd true, score_le hF hd false]

theorem full_signal (hF : Maxima K F)
    (hd : ScoreData K qubitTests (fun _ => Set.univ) a c s) :
    1 - ∑ j, (1 - s j / |c j|) = signal K F := by
  have he (j : Bool) : s j / |c j| = guessingSuccess K (readout j) (other j) (F j) := by
    refine le_antisymm (score_le hF hd j) ?_
    have hm := (hd j).2
    change IsLUB (orientedScores _ _ _ K (projectorState (readout j))
      (projectorState (other j))) (s j) at hm
    simp only [projectorState, (readout_density j).2, (other_density j).2, inv_one, one_smul] at hm
    apply (le_div_iff₀ (abs_pos.mpr (hd j).1)).mpr
    apply hm.1
    refine ⟨F j, Set.mem_univ _, (hF j).1, ?_⟩
    rw [orientedScore_eq, mul_comm]
  rw [Fintype.sum_bool, he true, he false, signal]
  ring

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection
