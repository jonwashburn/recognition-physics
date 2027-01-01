import RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Real.Sign

namespace RecognitionPhysics.Consciousness.SupremumDecisionRecovery

open Matrix
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.PerfectEffectRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
set_option maxHeartbeats 1000000

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

lemma binaryEffect_iff_mem_Icc (F : Matrix O O ℂ) :
    IsBinaryEffect F ↔ F ∈ Set.Icc (0 : Matrix O O ℂ) 1 := by
  simp only [IsBinaryEffect, Set.mem_Icc, Matrix.nonneg_iff_posSemidef,
    Matrix.le_iff, sub_zero]

theorem isCompact_binaryEffects :
    IsCompact {F : Matrix O O ℂ | IsBinaryEffect F} := by
  letI : CStarAlgebra (Matrix O O ℂ) := {}
  letI : ProperSpace (Matrix O O ℂ) := FiniteDimensional.proper ℂ _
  have heq : {F : Matrix O O ℂ | IsBinaryEffect F} = Set.Icc 0 1 := by
    ext F
    exact binaryEffect_iff_mem_Icc F
  rw [heq]
  apply (isCompact_closedBall (0 : Matrix O O ℂ) 1).of_isClosed_subset isClosed_Icc
  intro F hF
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (CStarAlgebra.norm_le_one_iff_of_nonneg F hF.1).mpr hF.2

lemma continuous_effectProbability (K : A → Matrix O I ℂ) (ρ : Matrix I I ℂ) :
    Continuous (effectProbability K ρ) := by
  unfold effectProbability
  fun_prop

lemma continuous_guessingSuccess (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) :
    Continuous (guessingSuccess K ρ σ) := by
  unfold guessingSuccess
  exact ((continuous_effectProbability K ρ).add
    ((continuous_effectProbability K σ).comp (continuous_const.sub continuous_id))).div_const 2

theorem exists_maximizing_effect (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) :
    ∃ F : Matrix O O ℂ, IsBinaryEffect F ∧
      ∀ G : Matrix O O ℂ, IsBinaryEffect G →
        guessingSuccess K ρ σ G ≤ guessingSuccess K ρ σ F := by
  have hne : {F : Matrix O O ℂ | IsBinaryEffect F}.Nonempty :=
    ⟨0, Matrix.PosSemidef.zero, by simpa using (Matrix.PosSemidef.one :
      (1 : Matrix O O ℂ).PosSemidef)⟩
  obtain ⟨F, hF, hmax⟩ := isCompact_binaryEffects.exists_isMaxOn hne
    (continuous_guessingSuccess K ρ σ).continuousOn
  exact ⟨F, hF, hmax⟩

def attainableSuccesses (available : Set (Matrix O O ℂ))
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) : Set ℝ :=
  {p | ∃ F ∈ available, IsBinaryEffect F ∧ p = guessingSuccess K ρ σ F}

theorem success_isLUB_one_supplies_perfect_effect
    (available : Set (Matrix O O ℂ)) (K : A → Matrix O I ℂ)
    (hTP : KrausTracePreserving K) {ρ σ : Matrix I I ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hsup : IsLUB (attainableSuccesses available K ρ σ) 1) :
    PerfectlyDistinguished K ρ σ := by
  obtain ⟨F, hF, hmax⟩ := exists_maximizing_effect K ρ σ
  have hub : guessingSuccess K ρ σ F ∈
      upperBounds (attainableSuccesses available K ρ σ) := by
    rintro p ⟨G, _, hG, rfl⟩
    exact hmax G hG
  have hp : guessingSuccess K ρ σ F = 1 :=
    le_antisymm (guessingSuccess_bounds K hTP hρ hσ hF).2 (hsup.2 hub)
  exact ⟨F, hF.1, hF.2, (guessingSuccess_one_iff K hTP hρ hσ hF).mp hp⟩

def orientedScore (a c : ℝ) (K : A → Matrix O I ℂ)
    (ρ σ : Matrix I I ℂ) (F : Matrix O O ℂ) : ℝ :=
  Real.sign c * (calibratedScore a c K ρ σ F - a)

lemma orientedScore_eq (a c : ℝ) (K : A → Matrix O I ℂ)
    (ρ σ : Matrix I I ℂ) (F : Matrix O O ℂ) :
    orientedScore a c K ρ σ F = |c| * guessingSuccess K ρ σ F := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp [orientedScore, calibratedScore, Real.sign_of_neg hc, abs_of_neg hc]
  · simp [orientedScore, calibratedScore]
  · simp [orientedScore, calibratedScore, Real.sign_of_pos hc, abs_of_pos hc]

def orientedScores (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) : Set ℝ :=
  {x | ∃ F ∈ available, IsBinaryEffect F ∧ x = orientedScore a c K ρ σ F}

def OrientedCalibratedSupremum (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) : Prop :=
  c ≠ 0 ∧ IsLUB (orientedScores available a c K ρ σ) |c|

theorem oriented_calibrated_supremum_perfectlyDistinguished
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hsup : OrientedCalibratedSupremum available a c K ρ σ) :
    PerfectlyDistinguished K ρ σ := by
  obtain ⟨F, hF, hmax⟩ := exists_maximizing_effect K ρ σ
  have hub : |c| * guessingSuccess K ρ σ F ∈
      upperBounds (orientedScores available a c K ρ σ) := by
    rintro x ⟨G, _, hG, rfl⟩
    rw [orientedScore_eq]
    exact mul_le_mul_of_nonneg_left (hmax G hG) (abs_nonneg c)
  have hle := hsup.2.2 hub
  have hbound := (guessingSuccess_bounds K hTP hρ hσ hF).2
  have hc : 0 < |c| := abs_pos.mpr hsup.1
  have hp : guessingSuccess K ρ σ F = 1 := by nlinarith
  exact ⟨F, hF.1, hF.2, (guessingSuccess_one_iff K hTP hρ hσ hF).mp hp⟩

def CalibratedExtremumPreserved (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) : Prop :=
  (0 < c ∧ IsLUB (attainableScores available a c K ρ σ) (a + c)) ∨
  (c < 0 ∧ IsGLB (attainableScores available a c K ρ σ) (a + c))

theorem calibrated_extremum_perfectlyDistinguished
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hsup : CalibratedExtremumPreserved available a c K ρ σ) :
    PerfectlyDistinguished K ρ σ := by
  obtain ⟨F, hF, hmax⟩ := exists_maximizing_effect K ρ σ
  have hbound := (guessingSuccess_bounds K hTP hρ hσ hF).2
  have hp : guessingSuccess K ρ σ F = 1 := by
    rcases hsup with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · have hub : calibratedScore a c K ρ σ F ∈
          upperBounds (attainableScores available a c K ρ σ) := by
        rintro x ⟨G, _, hG, rfl⟩
        have hh := hmax G hG
        dsimp [calibratedScore]
        nlinarith
      have hh := hs.2 hub
      dsimp [calibratedScore] at hh
      nlinarith
    · have hlb : calibratedScore a c K ρ σ F ∈
          lowerBounds (attainableScores available a c K ρ σ) := by
        rintro x ⟨G, _, hG, rfl⟩
        have hh := hmax G hG
        dsimp [calibratedScore]
        nlinarith
      have hh := hs.2 hlb
      dsimp [calibratedScore] at hh
      nlinarith
  exact ⟨F, hF.1, hF.2, (guessingSuccess_one_iff K hTP hρ hσ hF).mp hp⟩

lemma oriented_isLUB_of_perfect_available_guess
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hp : ∃ F ∈ available, IsBinaryEffect F ∧ guessingSuccess K ρ σ F = 1) :
    IsLUB (orientedScores available a c K ρ σ) |c| := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨G, _, hG, rfl⟩
    rw [orientedScore_eq]
    have hb := (guessingSuccess_bounds K hTP hρ hσ hG).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg c)
  · intro b hb
    obtain ⟨F, hav, hF, hp⟩ := hp
    apply hb
    exact ⟨F, hav, hF, by rw [orientedScore_eq, hp, mul_one]⟩

theorem equal_oriented_suprema_transfer_perfect_guess
    {S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (sourceAvailable : Set (Matrix S S ℂ)) (available : Set (Matrix O O ℂ))
    (a c value : ℝ) (L : B → Matrix S I ℂ) (K : A → Matrix O I ℂ)
    (hL : KrausTracePreserving L) (hK : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) (hc : c ≠ 0)
    (hsource : IsLUB (orientedScores sourceAvailable a c L ρ σ) value)
    (hreport : IsLUB (orientedScores available a c K ρ σ) value)
    (hp : ∃ F ∈ sourceAvailable, IsBinaryEffect F ∧ guessingSuccess L ρ σ F = 1) :
    PerfectlyDistinguished K ρ σ := by
  have hv : value = |c| := hsource.unique
    (oriented_isLUB_of_perfect_available_guess sourceAvailable a c L hL hρ hσ hp)
  subst value
  exact oriented_calibrated_supremum_perfectlyDistinguished available a c K hK
    hρ hσ ⟨hc, hreport⟩

end
end RecognitionPhysics.Consciousness.SupremumDecisionRecovery
