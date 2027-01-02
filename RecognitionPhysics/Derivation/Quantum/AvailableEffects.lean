import RecognitionPhysics.Derivation.Quantum.Generator

namespace RecognitionPhysics.Derivation.Quantum.AvailableEffects

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open Matrix SharpCriterion SharpRate BornBridge UnitaryStep Generator
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {A I O J : Type} [Fintype A] [Fintype I] [Fintype O]
  [DecidableEq I] [DecidableEq O]
  {K : A → Matrix O I ℂ} {S : J → Matrix I I ℂ}

/-- Effects accessible up to arbitrarily small error. Intersect with the
binary effects before taking closure. -/
def access (E : Set (Matrix O O ℂ)) :=
  closure {F ∈ E | IsBinaryEffect F}

theorem binary {E : Set (Matrix O O ℂ)} {F : Matrix O O ℂ} (h : F ∈ access E) :
    IsBinaryEffect F :=
  closure_minimal (s := {G ∈ E | IsBinaryEffect G}) (fun _ hx => hx.2)
    isCompact_binaryEffects.isClosed h

theorem access_score {E : Set (Matrix O O ℂ)} {a c : ℝ}
    {ρ σ : Matrix I I ℂ} (hk : KrausTracePreserving K)
    (hr : IsDensity ρ) (hs : IsDensity σ) (hc : c ≠ 0) :
    IsLUB (orientedScores E a c K ρ σ) |c| ↔
      ∃ F ∈ access E, guessingSuccess K ρ σ F = 1 := by
  have transfer (b : ℝ) (hb : b ∈ upperBounds (orientedScores E a c K ρ σ)) :
      access E ⊆ {F | |c| * guessingSuccess K ρ σ F ≤ b} := by
    refine closure_minimal ?_
      (isClosed_le (continuous_const.mul (continuous_guessingSuccess K ρ σ)) continuous_const)
    rintro F ⟨he,hf⟩
    simpa only [Set.mem_setOf_eq,orientedScore_eq] using
      hb (show orientedScore a c K ρ σ F ∈ orientedScores E a c K ρ σ from ⟨F,he,hf,rfl⟩)
  constructor
  · intro h
    have compact : IsCompact (access E) :=
      isCompact_binaryEffects.of_isClosed_subset isClosed_closure (fun _ hg => binary hg)
    obtain ⟨_,P,he,hp,rfl⟩ := h.nonempty
    obtain ⟨F,hf,hm⟩ := compact.exists_isMaxOn ⟨P,subset_closure ⟨he,hp⟩⟩
      (continuous_guessingSuccess K ρ σ).continuousOn
    refine ⟨F,hf,le_antisymm (guessingSuccess_bounds K hk hr hs (binary hf)).2 ?_⟩
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hc)
    rw [mul_one]
    apply h.2
    rintro _ ⟨G,he',hg,rfl⟩
    rw [orientedScore_eq]
    exact mul_le_mul_of_nonneg_left (hm (subset_closure ⟨he',hg⟩)) (abs_nonneg _)
  · rintro ⟨F,hf,he⟩
    constructor
    · rintro _ ⟨G,_,hg,rfl⟩
      rw [orientedScore_eq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (guessingSuccess_bounds K hk hr hs hg).2 (abs_nonneg c)
    · intro b hb
      have ht : |c| * guessingSuccess K ρ σ F ≤ b := transfer b hb hf
      rwa [he,mul_one] at ht


theorem densities (hs : Sharp S) (j : J) :
    IsDensity (projectorState (positiveProjection (S j))) ∧
    IsDensity (projectorState (negativeProjection (S j))) := by
  have hp := positiveProjection_hermitian (hs.hermitian j)
  have hp' := positiveProjection_idempotent (hs.involution j)
  have hn := negativeProjection_hermitian (hs.hermitian j)
  have hn' := negativeProjection_idempotent (hs.involution j)
  exact ⟨⟨projectorState_posSemidef hp hp',projectorState_trace hp hp' (hs.positive j)⟩,
    ⟨projectorState_posSemidef hn hn',projectorState_trace hn hn' (hs.negative j)⟩⟩

theorem intertwines_iff (hk : KrausTracePreserving K) (hs : Sharp S) (j : J)
    {F : Matrix O O ℂ} (hf : IsBinaryEffect F) :
    (∀ b, F * K b = K b * positiveProjection (S j)) ↔
      guessingSuccess K (projectorState (positiveProjection (S j)))
        (projectorState (negativeProjection (S j))) F = 1 := by
  constructor
  · intro h
    obtain ⟨hp,hn⟩ := densities hs j
    have he (X : Matrix I I ℂ) :
        F * krausReport K X = krausReport K (positiveProjection (S j) * X) := by
      unfold krausReport
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc _ (positiveProjection _)]
    have hpp := positiveProjection_idempotent (hs.involution j)
    have hpn : positiveProjection (S j) * negativeProjection (S j) = 0 := by
      have ha := congrArg (positiveProjection (S j) * ·) (projections_add (S j))
      dsimp only at ha
      rw [Matrix.mul_add,hpp,Matrix.mul_one] at ha
      exact add_left_cancel (ha.trans (add_zero _).symm)
    classical
    rw [guessingSuccess_one_iff K hk hp hn hf,he,he,krausReport_trace _ hk,krausReport_trace _ hk]
    unfold projectorState
    rw [Matrix.mul_smul,Matrix.mul_smul,hpp,hpn,smul_zero,trace_zero]
    exact ⟨hp.2,rfl⟩
  · intro h b
    have he := test_error K hk hs j hf
    rw [h,sub_self,mul_zero] at he
    classical
    have hb := Finset.single_le_sum
      (f := fun a => energy (F * K a - K a * positiveProjection (S j)))
      (fun _ _ => energy_nonneg _) (Finset.mem_univ b)
    exact sub_eq_zero.mp ((energy_zero_iff _).mp
      (le_antisymm (hb.trans he) (energy_nonneg _)))


/-- A perfect branch score requires precisely the right effects in the
closure of the allowed binary effects, for any finite channel. -/
theorem branch_iff {read : (A × O × I → ℂ) → ℝ} (hr : ReadLaw read)
    (hk : KrausTracePreserving K) (hs : Sharp S)
    (E : J → Set (Matrix O O ℂ)) (a c : J → ℝ) :
    BranchData read K S E a c (fun j => |c j|) ↔
      ∀ j, c j ≠ 0 ∧ ∃ F ∈ access (E j), ∀ b, F * K b = K b * positiveProjection (S j) := by
  rw [data_iff hr hk hs,ScoreData]
  apply forall_congr'
  intro j
  apply and_congr_right
  intro hc
  obtain ⟨hp,hn⟩ := densities hs j
  rw [access_score hk hp hn hc]
  apply exists_congr
  intro F
  apply and_congr_right
  intro hf
  exact (intertwines_iff hk hs j (binary hf)).symm

omit [Fintype O] in
theorem singleton_access {P F : Matrix O O ℂ} (hp : IsBinaryEffect P) :
    F ∈ access {P} ↔ F = P := by
  have e : {G ∈ ({P} : Set (Matrix O O ℂ)) | IsBinaryEffect G} = {P} := by
    ext G
    simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
    exact ⟨fun h => h.1,fun h => ⟨h,h.symm ▸ hp⟩⟩
  rw [access,e,isClosed_singleton.closure_eq,Set.mem_singleton_iff]

omit [Fintype O] in
theorem full_access {F : Matrix O O ℂ} (hf : IsBinaryEffect F) :
    F ∈ access Set.univ := subset_closure ⟨Set.mem_univ _,hf⟩


/-- For a unitary channel the sole perfect effect is the transported
positive projector, independently of the Kraus representation. -/
theorem unitary_iff {D : A → Matrix I I ℂ} {U : Matrix I I ℂ}
    {read : (A × I × I → ℂ) → ℝ} (hr : ReadLaw read) (hk : KrausTracePreserving D)
    (hu : Implements D U) (hs : Sharp S) (E : J → Set (Matrix I I ℂ)) (a c : J → ℝ) :
    BranchData read D S E a c (fun j => |c j|) ↔
      ∀ j, c j ≠ 0 ∧ U * positiveProjection (S j) * Uᴴ ∈ access (E j) := by
  let T : Fin 1 → Matrix I I ℂ := fun _ => U
  have ht : KrausTracePreserving T := by simp [KrausTracePreserving,T,hu.1]
  have e (X : Matrix I I ℂ) : krausReport D X = krausReport T X := by
    rw [hu.2.2.1]
    simp [krausReport,T]
  rw [data_iff hr hk hs,ScoreData]
  apply forall_congr'
  intro j
  apply and_congr_right
  intro hc
  obtain ⟨hp,hn⟩ := densities hs j
  rw [access_score hk hp hn hc]
  simp only [guessingSuccess,effectProbability,e]
  constructor
  · rintro ⟨F,hf,he⟩
    have hi := (intertwines_iff ht hs j (binary hf)).mpr he 0
    have heq : U * positiveProjection (S j) * Uᴴ = F := by
      change F * U = U * positiveProjection (S j) at hi
      rw [← hi,Matrix.mul_assoc,hu.2.1,Matrix.mul_one]
    rwa [heq]
  · intro hf
    refine ⟨_,hf,(intertwines_iff ht hs j (binary hf)).mp ?_⟩
    intro b
    dsimp only [T]
    rw [Matrix.mul_assoc _ Uᴴ U,hu.1,Matrix.mul_one]

end
end RecognitionPhysics.Derivation.Quantum.AvailableEffects
