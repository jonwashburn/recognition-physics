import RecognitionPhysics.Consciousness.PerfectEffectRecovery

namespace RecognitionPhysics.Consciousness.CalibratedDecisionRecovery

open Matrix
open RecognitionPhysics.Ethics.DecisionRecoveryAlgebra
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.PerfectEffectRecovery
open scoped BigOperators ComplexOrder

noncomputable section

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

def IsDensity (ρ : Matrix I I ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def IsBinaryEffect (F : Matrix O O ℂ) : Prop :=
  F.PosSemidef ∧ (1 - F).PosSemidef

lemma krausReport_posSemidef (K : A → Matrix O I ℂ)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) : (krausReport K ρ).PosSemidef :=
  Matrix.posSemidef_sum _ (fun a _ => hρ.mul_mul_conjTranspose_same (K a))

lemma trace_mul_posSemidef_nonneg {F ρ : Matrix O O ℂ}
    (hF : F.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (F * ρ).trace := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hρ
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle F B.conjTranspose B]
  exact (hF.mul_mul_conjTranspose_same B).trace_nonneg

def effectProbability (K : A → Matrix O I ℂ) (ρ : Matrix I I ℂ)
    (F : Matrix O O ℂ) : ℝ := (F * krausReport K ρ).trace.re

lemma effectProbability_nonneg (K : A → Matrix O I ℂ)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef)
    {F : Matrix O O ℂ} (hF : F.PosSemidef) : 0 ≤ effectProbability K ρ F :=
  (Complex.nonneg_iff.mp
    (trace_mul_posSemidef_nonneg hF (krausReport_posSemidef K hρ))).1

lemma effectProbability_complement (K : A → Matrix O I ℂ)
    (hTP : KrausTracePreserving K) {ρ : Matrix I I ℂ} (hρ : ρ.trace = 1)
    (F : Matrix O O ℂ) :
    effectProbability K ρ (1 - F) = 1 - effectProbability K ρ F := by
  simp only [effectProbability, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    krausReport_trace K hTP, hρ, Complex.sub_re, Complex.one_re]

lemma effectProbability_bounds (K : A → Matrix O I ℂ)
    (hTP : KrausTracePreserving K) {ρ : Matrix I I ℂ} (hρ : IsDensity ρ)
    {F : Matrix O O ℂ} (hF : IsBinaryEffect F) :
    0 ≤ effectProbability K ρ F ∧ effectProbability K ρ F ≤ 1 := by
  refine ⟨effectProbability_nonneg K hρ.1 hF.1, ?_⟩
  have hh := effectProbability_nonneg K hρ.1 hF.2
  rw [effectProbability_complement K hTP hρ.2] at hh
  linarith

lemma effect_trace_eq_of_probability (K : A → Matrix O I ℂ)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef)
    {F : Matrix O O ℂ} (hF : F.PosSemidef)
    {p : ℝ} (hp : effectProbability K ρ F = p) :
    (F * krausReport K ρ).trace = (p : ℂ) := by
  have hi := (Complex.nonneg_iff.mp
    (trace_mul_posSemidef_nonneg hF (krausReport_posSemidef K hρ))).2
  apply Complex.ext
  · exact hp
  · simpa using hi.symm

def guessingSuccess (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ)
    (F : Matrix O O ℂ) : ℝ :=
  (effectProbability K ρ F + effectProbability K σ (1 - F)) / 2

lemma guessingSuccess_bounds (K : A → Matrix O I ℂ)
    (hTP : KrausTracePreserving K) {ρ σ : Matrix I I ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ)
    {F : Matrix O O ℂ} (hF : IsBinaryEffect F) :
    0 ≤ guessingSuccess K ρ σ F ∧ guessingSuccess K ρ σ F ≤ 1 := by
  have hFc : IsBinaryEffect (1 - F) := ⟨hF.2, by simpa using hF.1⟩
  have hp := effectProbability_bounds K hTP hρ hF
  have hq := effectProbability_bounds K hTP hσ hFc
  dsimp [guessingSuccess]
  constructor <;> linarith

lemma guessingSuccess_one_iff (K : A → Matrix O I ℂ)
    (hTP : KrausTracePreserving K) {ρ σ : Matrix I I ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ)
    {F : Matrix O O ℂ} (hF : IsBinaryEffect F) :
    guessingSuccess K ρ σ F = 1 ↔
      (F * krausReport K ρ).trace = 1 ∧ (F * krausReport K σ).trace = 0 := by
  have hp := effectProbability_bounds K hTP hρ hF
  have hq := effectProbability_bounds K hTP hσ hF
  have hc := effectProbability_complement K hTP hσ.2 F
  constructor
  · intro hs
    dsimp [guessingSuccess] at hs
    have hp1 : effectProbability K ρ F = 1 := by linarith
    have hq0 : effectProbability K σ F = 0 := by linarith
    exact ⟨by simpa using effect_trace_eq_of_probability K hρ.1 hF.1 hp1,
      by simpa using effect_trace_eq_of_probability K hσ.1 hF.1 hq0⟩
  · rintro ⟨hp1, hq0⟩
    have hp' : effectProbability K ρ F = 1 := by simp [effectProbability, hp1]
    have hq' : effectProbability K σ F = 0 := by simp [effectProbability, hq0]
    dsimp [guessingSuccess]
    linarith

def calibratedScore (a c : ℝ) (K : A → Matrix O I ℂ)
    (ρ σ : Matrix I I ℂ) (F : Matrix O O ℂ) : ℝ :=
  a + c * guessingSuccess K ρ σ F

lemma calibratedScore_ideal_iff (a c : ℝ) (hc : c ≠ 0)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) (F : Matrix O O ℂ) :
    calibratedScore a c K ρ σ F = a + c ↔ guessingSuccess K ρ σ F = 1 := by
  constructor
  · intro h
    exact affine_consequence_injective (a := a) hc (by simpa [calibratedScore] using h)
  · intro h
    simp [calibratedScore, h]

def attainableScores (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) : Set ℝ :=
  {x | ∃ F ∈ available, IsBinaryEffect F ∧ x = calibratedScore a c K ρ σ F}

def CalibratedOptimumAt (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) (value : ℝ) : Prop :=
  (0 < c ∧ IsGreatest (attainableScores available a c K ρ σ) value) ∨
  (c < 0 ∧ IsLeast (attainableScores available a c K ρ σ) value)

lemma ideal_isGreatest_iff (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (hc : 0 < c) (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    IsGreatest (attainableScores available a c K ρ σ) (a + c) ↔
      ∃ F ∈ available, IsBinaryEffect F ∧ guessingSuccess K ρ σ F = 1 := by
  constructor
  · rintro ⟨⟨F, hav, hF, hscore⟩, _⟩
    exact ⟨F, hav, hF, (calibratedScore_ideal_iff a c hc.ne' K ρ σ F).mp
      hscore.symm⟩
  · rintro ⟨F, hav, hF, hp⟩
    refine ⟨⟨F, hav, hF, ((calibratedScore_ideal_iff a c hc.ne' K ρ σ F).mpr hp).symm⟩,
      ?_⟩
    rintro x ⟨G, _, hG, rfl⟩
    have hb := (guessingSuccess_bounds K hTP hρ hσ hG).2
    dsimp [calibratedScore]
    nlinarith

lemma ideal_isLeast_iff (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (hc : c < 0) (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    IsLeast (attainableScores available a c K ρ σ) (a + c) ↔
      ∃ F ∈ available, IsBinaryEffect F ∧ guessingSuccess K ρ σ F = 1 := by
  constructor
  · rintro ⟨⟨F, hav, hF, hscore⟩, _⟩
    exact ⟨F, hav, hF, (calibratedScore_ideal_iff a c hc.ne K ρ σ F).mp
      hscore.symm⟩
  · rintro ⟨F, hav, hF, hp⟩
    refine ⟨⟨F, hav, hF, ((calibratedScore_ideal_iff a c hc.ne K ρ σ F).mpr hp).symm⟩,
      ?_⟩
    rintro x ⟨G, _, hG, rfl⟩
    have hb := (guessingSuccess_bounds K hTP hρ hσ hG).2
    dsimp [calibratedScore]
    nlinarith

def PreservesCalibratedOptimum (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) : Prop :=
  (0 < c ∧ IsGreatest (attainableScores available a c K ρ σ) (a + c)) ∨
  (c < 0 ∧ IsLeast (attainableScores available a c K ρ σ) (a + c))

theorem preserved_calibrated_optimum_supplies_available_perfect_effect
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hopt : PreservesCalibratedOptimum available a c K ρ σ) :
    ∃ F ∈ available, IsBinaryEffect F ∧
      (F * krausReport K ρ).trace = 1 ∧ (F * krausReport K σ).trace = 0 := by
  have hp : ∃ F ∈ available, IsBinaryEffect F ∧ guessingSuccess K ρ σ F = 1 := by
    rcases hopt with ⟨hc, hmax⟩ | ⟨hc, hmin⟩
    · exact (ideal_isGreatest_iff available a c hc K hTP hρ hσ).mp hmax
    · exact (ideal_isLeast_iff available a c hc K hTP hρ hσ).mp hmin
  obtain ⟨F, hav, hF, hs⟩ := hp
  exact ⟨F, hav, hF, (guessingSuccess_one_iff K hTP hρ hσ hF).mp hs⟩

theorem preserved_calibrated_optimum_perfectlyDistinguished
    (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hopt : PreservesCalibratedOptimum available a c K ρ σ) :
    PerfectlyDistinguished K ρ σ := by
  obtain ⟨F, _, hF, hp, hm⟩ :=
    preserved_calibrated_optimum_supplies_available_perfect_effect available a c K hTP hρ hσ hopt
  exact ⟨F, hF.1, hF.2, hp, hm⟩

lemma calibrated_optimum_value_of_perfect_guess
    (available : Set (Matrix O O ℂ)) (a c value : ℝ)
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hopt : CalibratedOptimumAt available a c K ρ σ value)
    (hp : ∃ F ∈ available, IsBinaryEffect F ∧ guessingSuccess K ρ σ F = 1) :
    value = a + c := by
  rcases hopt with ⟨hc, hmax⟩ | ⟨hc, hmin⟩
  · exact hmax.unique ((ideal_isGreatest_iff available a c hc K hTP hρ hσ).mpr hp)
  · exact hmin.unique ((ideal_isLeast_iff available a c hc K hTP hρ hσ).mpr hp)

theorem equal_calibrated_optima_transfer_perfect_guess
    {S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (sourceAvailable : Set (Matrix S S ℂ)) (available : Set (Matrix O O ℂ))
    (a c value : ℝ) (L : B → Matrix S I ℂ) (K : A → Matrix O I ℂ)
    (hL : KrausTracePreserving L) (hK : KrausTracePreserving K)
    {ρ σ : Matrix I I ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hsource : CalibratedOptimumAt sourceAvailable a c L ρ σ value)
    (hreport : CalibratedOptimumAt available a c K ρ σ value)
    (hp : ∃ F ∈ sourceAvailable, IsBinaryEffect F ∧ guessingSuccess L ρ σ F = 1) :
    ∃ F ∈ available, IsBinaryEffect F ∧
      (F * krausReport K ρ).trace = 1 ∧ (F * krausReport K σ).trace = 0 := by
  have hv := calibrated_optimum_value_of_perfect_guess sourceAvailable a c value
    L hL hρ hσ hsource hp
  subst value
  exact preserved_calibrated_optimum_supplies_available_perfect_effect
    available a c K hK hρ hσ hreport

lemma calibratedScore_zero_contrast (a : ℝ) (K : A → Matrix O I ℂ)
    (ρ σ : Matrix I I ℂ) (F : Matrix O O ℂ) :
    calibratedScore a 0 K ρ σ F = a := by
  simp [calibratedScore]

lemma not_preserves_zero_contrast (available : Set (Matrix O O ℂ)) (a : ℝ)
    (K : A → Matrix O I ℂ) (ρ σ : Matrix I I ℂ) :
    ¬ PreservesCalibratedOptimum available a 0 K ρ σ := by
  simp [PreservesCalibratedOptimum]

end
end RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
