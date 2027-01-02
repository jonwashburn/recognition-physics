import RecognitionPhysics.Derivation.Quantum.BornTrace

namespace RecognitionPhysics.Derivation.Quantum.BornBridge

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion SharpRate
open Matrix
open scoped ComplexOrder

noncomputable section

variable {I O A J : Type} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

/-- Scores computed solely from the two branch readings, with equal
priors, affine calibration and the sign of the contrast. For each
outcome pair the matrices are allowed to range over all factorizations.
Availability is expressed in terms of the induced first effect. -/
def branchScores (read : (A × O × I → ℂ) → ℝ)
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) : Set ℝ :=
  {x | ∃ (B U : Matrix I I ℂ) (C D : Matrix O O ℂ),
    B * Bᴴ = ρ ∧ U * Uᴴ = σ ∧ Cᴴ * C ∈ available ∧ Cᴴ * C + Dᴴ * D = 1 ∧
    x = Real.sign c *
      ((a + c * ((read (amplitudes K B C) + read (amplitudes K U D)) / 2)) - a)}

variable {read : (A × O × I → ℂ) → ℝ}
  {K : A → Matrix O I ℂ} {S : J → Matrix I I ℂ}

/-- Equality of sets transfers both attained optima and nonattained
suprema. The available effects need not be closed. -/
theorem branchScores_eq (h : ReadLaw read) (hk : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (available : Set (Matrix O O ℂ)) (a c : ℝ) :
    branchScores read available a c K ρ σ = orientedScores available a c K ρ σ := by
  ext x
  constructor
  · rintro ⟨B,U,C,D,hb,hu,ha,he,rfl⟩
    have hf := effect_of_selectors C D he
    have hd : Dᴴ * D = 1 - Cᴴ * C := by rw [← he,add_sub_cancel_left]
    have hg : IsBinaryEffect (1 - Cᴴ * C) := ⟨hf.2,by simpa using hf.1⟩
    refine ⟨Cᴴ * C,ha,hf,?_⟩
    rw [read_eq_effect h hk hρ hf hb (C := C) rfl, read_eq_effect h hk hσ hg hu hd]
    rfl
  · rintro ⟨F,ha,hf,rfl⟩
    obtain ⟨B,hb⟩ := preparation hρ
    obtain ⟨U,hu⟩ := preparation hσ
    obtain ⟨C,D,hc,hd⟩ := selectors hf
    have hg : IsBinaryEffect (1-F) := ⟨hf.2,by simpa using hf.1⟩
    refine ⟨B,U,C,D,hb,hu,by rw [hc]; exact ha,by rw [hc,hd,add_comm,sub_add_cancel],?_⟩
    rw [read_eq_effect h hk hρ hf hb hc,read_eq_effect h hk hσ hg hu hd]
    rfl


variable {available : J → Set (Matrix O O ℂ)} {a c s : J → ℝ}

private theorem pair_density (hs : Sharp S) (j : J) :
    IsDensity (projectorState (positiveProjection (S j))) ∧
    IsDensity (projectorState (negativeProjection (S j))) := by
  have hp := positiveProjection_hermitian (hs.hermitian j)
  have hp' := positiveProjection_idempotent (hs.involution j)
  have hn := negativeProjection_hermitian (hs.hermitian j)
  have hn' := negativeProjection_idempotent (hs.involution j)
  exact ⟨⟨projectorState_posSemidef hp hp',projectorState_trace hp hp' (hs.positive j)⟩,
    ⟨projectorState_posSemidef hn hn',projectorState_trace hn hn' (hs.negative j)⟩⟩

/-- Scores for the two normalized eigenspaces are reported as actual
least upper bounds, with nonzero contrast of either sign. -/
def BranchData (read : (A × O × I → ℂ) → ℝ)
    (K : A → Matrix O I ℂ) (S : J → Matrix I I ℂ)
    (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ) : Prop :=
  ∀ j, c j ≠ 0 ∧ IsLUB (branchScores read (available j) (a j) (c j) K
    (projectorState (positiveProjection (S j)))
    (projectorState (negativeProjection (S j)))) (s j)

theorem data_iff (h : ReadLaw read) (hk : KrausTracePreserving K) (hs : Sharp S) :
    BranchData read K S available a c s ↔ ScoreData K S available a c s := by
  unfold BranchData ScoreData
  apply forall_congr'
  intro j
  obtain ⟨hp,hn⟩ := pair_density hs j
  rw [branchScores_eq h hk hp hn]

variable [DecidableEq A]

/-- Exact recovery of all matrices, including arbitrary finite reference
extensions, from perfect calibrated branch suprema. -/
theorem full_recovery [Nonempty I] (h : ReadLaw read) (hk : KrausTracePreserving K)
    (hs : Sharp S) (hm : ScalarJointCommutant S)
    (hd : BranchData read K S available a c (fun j => |c j|)) :
    FullRecoveryTarget K := by
  have hd' := (data_iff h hk hs).mp hd
  apply (recovery_iff hs).mpr hm K hk
  intro j
  obtain ⟨hp,hn⟩ := pair_density hs j
  exact oriented_calibrated_supremum_perfectlyDistinguished
    (available j) (a j) (c j) K hk hp hn (hd' j)


/-- Quantitative version. One decoder precedes the choice of tests,
reading law, available effects, calibration and score values. -/
theorem quantitative_recovery [Nonempty I] (K : A → Matrix O I ℂ)
    (hk : KrausTracePreserving K) :
    ∃ D : A ⊕ O → Matrix I O ℂ, KrausTracePreserving D ∧
      ∀ {J : Type} [Fintype J] (S : J → Matrix I I ℂ), Sharp S →
        ∀ κ : ℝ, 0 < κ → Gap S κ →
          ∀ (read : (A × O × I → ℂ) → ℝ), ReadLaw read →
            ∀ (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ),
              BranchData read K S available a c s →
                Recovers K D (4 * deficit S c s / κ) := by
  obtain ⟨D,hD,ht⟩ := universal_decoder K hk
  refine ⟨D,hD,?_⟩
  intro J' fj S hs κ hp hg r hr avail a c s hd
  exact ht S hs κ hp hg avail a c s ((data_iff hr hk hs).mp hd)

open RecognitionPhysics.Physics.BornRule RecognitionPhysics.Physics.BornRuleForcing

/-- The premises have an explicit model on every finite register set.
This witness is used only for the converse. -/
theorem exists_reading (ι : Type) [Fintype ι] :
    ∃ r : (ι → ℂ) → ℝ, ReadLaw r := by
  have hl : LedgerReadWitness sectorMeasure :=
    ⟨by intro ψ S; simp only [sectorMeasure_singleton]; rfl⟩
  let hr : RegisterLocalWitness sectorMeasure :=
    ⟨fun t => t ^ 2,sectorMeasure_singleton⟩
  have hp : ProbabilityLedgerLaws sectorMeasure :=
    ⟨sectorMeasure_total,fun ψ _ k => sectorMeasure_nonneg ψ {k},by
      intro ψ _ k hk
      simp [sectorMeasure_singleton,hk]⟩
  exact ⟨registers hr.g,ReadLaw.ledger sectorMeasure hl hr hp⟩


/-- Quantify over all output spaces, finite channels, readings and
available sets. Fixing an impossible set of effects would make such a
criterion vacuous. -/
def ForcesFromBranches (S : J → Matrix I I ℂ) : Prop :=
  ∀ {O A : Type} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (K : A → Matrix O I ℂ), KrausTracePreserving K →
      ∀ (read : (A × O × I → ℂ) → ℝ), ReadLaw read →
        ∀ (available : J → Set (Matrix O O ℂ)) (a c : J → ℝ),
          BranchData read K S available a c (fun j => |c j|) →
            FullRecoveryTarget K

/-- The exact sharp-test criterion persists when the inputs are the
amplitude branch scores rather than an assumed trace rule. -/
theorem branch_criterion [Nonempty I] (hs : Sharp S) :
    ForcesFromBranches S ↔ ScalarJointCommutant S := by
  constructor
  · intro h
    apply (recovery_iff hs).mp
    intro O' A' fo fa do' da K hk hperfect
    obtain ⟨r,hr⟩ := exists_reading (A' × O' × I)
    apply h K hk r hr (fun _ => Set.univ) (fun _ => 0) (fun _ => 1)
    apply (data_iff hr hk hs).mpr
    intro j
    obtain ⟨hp,hn⟩ := pair_density hs j
    obtain ⟨F,hf,hg,ht⟩ := hperfect j
    have he : IsBinaryEffect F := ⟨hf,hg⟩
    exact ⟨one_ne_zero, oriented_isLUB_of_perfect_available_guess Set.univ 0 1 K hk hp hn
      ⟨F,Set.mem_univ F,he,(guessingSuccess_one_iff K hk hp hn he).mpr ht⟩⟩
  · intro hm O' A' fo fa do' da K hk r hr avail a c hd
    exact full_recovery hr hk hs hm hd

end
end RecognitionPhysics.Derivation.Quantum.BornBridge
