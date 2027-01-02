import RecognitionPhysics.Derivation.Quantum.SharpCoherenceDecision

/-! # From branch readings to recovery and unitary interpolation -/

namespace RecognitionPhysics.Derivation.Quantum.SharpCoherence

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B]

open BornBridge ErasedDecision

variable [DecidableEq I] [DecidableEq O] {P ρ : Matrix I I ℂ} {E F : Matrix I O ℂ}
  {K : A → Matrix O I ℂ} {read : (A × I × B → ℂ) → ℝ}

theorem branch_read (law : ReadLaw read) (ht : KrausTracePreserving K)
    (he : Eᴴ * E + Fᴴ * F = 1) (hρ : IsDensity ρ)
    {M : Matrix I B ℂ} (hm : M * Mᴴ = ρ) :
    read (amplitudes K M E) = (krausReport (select E K) ρ).trace.re := by
  have hs : krausReport (select E K) ρ = E * krausReport K ρ * Eᴴ := by
    simp only [select,krausReport,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
  rw [read_eq_effect law ht hρ (effect_of_selectors E F he) hm rfl,
    effectProbability,hs,trace_mul_cycle E (krausReport K ρ) Eᴴ]

/-- The two wrong-branch readings use normalized preparations of the two
    subspaces. The compatibility premise concerns the selected outputs. -/
theorem calibration_iff (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (law : ReadLaw read) (ht : KrausTracePreserving K) (he : Eᴴ * E + Fᴴ * F = 1)
    {M N : Matrix I B ℂ} (hm : M * Mᴴ = projectorState P)
    (hn' : N * Nᴴ = projectorState (1-P)) :
    Realizes P K E F ↔ read (amplitudes K N E) = 0 ∧ read (amplitudes K M F) = 0 ∧
      Undisturbed P (select E K) (select F K) := by
  have ha : IsDensity (projectorState P) :=
    ⟨projectorState_posSemidef hP hp,projectorState_trace hP hp hn⟩
  have hb : IsDensity (projectorState (1-P)) :=
    ⟨projectorState_posSemidef (isHermitian_one.sub hP) (complement_square hp),
      projectorState_trace (isHermitian_one.sub hP) (complement_square hp)
        (sub_ne_zero.mpr ho.symm)⟩
  rw [realizes_iff hP hp, branch_read law ht he hb hn',
    branch_read law ht ((add_comm _ _).trans he) ha hm, and_iff_right he]
  rfl

/-- All compatible channels predict the same two branch readings
    regardless of their different recovery errors. -/
theorem readings (hp : P * P = P) (hr : Realizes P K E F)
    (law : ReadLaw read) (hρ : IsDensity ρ) {M : Matrix I B ℂ} (hm : M * Mᴴ = ρ) :
    read (amplitudes K M E) = (P * ρ).trace.re ∧
    read (amplitudes K M F) = ((1-P) * ρ).trace.re := by
  have ht := complete hr hp
  rw [branch_read law ht hr.1 hρ hm,branch_read law ht ((add_comm _ _).trans hr.1) hρ hm,
    hr.2.1.weight hp,hr.2.2.weight (complement_square hp)]
  exact ⟨rfl,rfl⟩


/-- With equal input and output carriers, this same decision tests
    for existence of a unitary interpolation through the given step. -/
theorem from_readings (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1) :
    ∃ X Y : Matrix I I ℂ, Pure X ∧ Pure Y ∧ X * Y = 0 ∧
      krausReport (dephase P) X = krausReport (dephase P) Y ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
        {K : A → Matrix I I ℂ} {E F : Matrix I I ℂ}
        {M N : Matrix I B ℂ} {read : (A × I × B → ℂ) → ℝ},
        ReadLaw read → KrausTracePreserving K → Eᴴ * E + Fᴴ * F = 1 →
        M * Mᴴ = projectorState P → N * Nᴴ = projectorState (1-P) →
        read (amplitudes K N E) = 0 → read (amplitudes K M F) = 0 →
        Undisturbed P (select E K) (select F K) →
          ∃ s : ℝ, IsGreatest (successes K X Y) s ∧ IsLeast (rates K) (1-s) ∧
            (FullRecoveryTarget K ↔ s = 1) ∧ ((∃ H W, Interpolation K H W) ↔ s = 1) := by
  obtain ⟨X,Y,hx,hy,hxy,he,hd⟩ := one_decision hP hp hn ho
  refine ⟨X,Y,hx,hy,hxy,he,?_⟩
  intro A B fa fb da K E F M N read law ht hc hm hn' h₁ h₂ hu
  have hr := (calibration_iff hP hp hn ho law ht hc hm hn').mpr ⟨h₁,h₂,hu⟩
  obtain ⟨s,hs,hl,hi⟩ := hd hr
  refine ⟨s,hs,hl,hi,?_⟩
  constructor
  · rintro ⟨_,_,hw⟩
    exact hi.mp hw.2.1.recovers
  · intro h
    letI := inhabited hn
    obtain ⟨U,hU⟩ := square_unitary K ht (hi.mpr h)
    exact hU.interpolation

end
end RecognitionPhysics.Derivation.Quantum.SharpCoherence
