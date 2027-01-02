import RecognitionPhysics.Derivation.Quantum.PredictedEffects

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

variable {A I J : Type} [Fintype A] [Fintype I]
  [DecidableEq I]
  {K : A → Matrix I I ℂ} {U : Matrix I I ℂ} {S : J → Matrix I I ℂ}

variable {L : A → Matrix I I ℂ} {H G : Matrix I I ℂ} {W V : ℝ → Matrix I I ℂ}
    {read : (Fin 1 × I × I → ℂ) → ℝ}

theorem step_tp (k : Interpolation L G V) (t : ℝ) :
    KrausTracePreserving (step V t) := by
  simp [KrausTracePreserving,step,k.2.2.2.2.2.1 t]

theorem step_implements (k : Interpolation L G V) (t : ℝ) :
    Implements (step V t) (V t) := by
  apply implements_of_report (k.2.2.2.2.2.1 t)
  intro X
  simp [step,krausReport]

/-- Under the two interpolation premises, testing only the predicted
binary effect is exactly the generator comparison at that time. -/
theorem sample_iff (h : Interpolation K H W) (k : Interpolation L G V)
    (hr : ReadLaw read) (hs : Sharp S) (a c : J → ℝ) (hc : ∀ j, c j ≠ 0) (t : ℝ) :
    BranchData read (step V t) S (predicted (W t) S) a c (fun j => |c j|) ↔
    TestsAgree S W V t := by
  rw [unitary_iff hr (step_tp k t) (step_implements k t) hs,TestsAgree]
  apply forall_congr'
  intro j
  rw [and_iff_right (hc j),predicted,singleton_access (predicted_effect (h.2.2.2.2.2.1 t) hs j),
    test_iff h k t (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j)) (hs.positive j)]
  exact eq_comm

/-- A common time-one channel and the fixed effects at one irrational
time determine a Hermitian generator modulo scalar shifts. -/
theorem sample_offset [Nonempty I] (h : Interpolation K H W) (k : Interpolation K G V)
    (hr : ReadLaw read) (hs : Sharp S) (hm : ScalarJointCommutant S)
    (a c : J → ℝ) (hc : ∀ j, c j ≠ 0) {θ : ℝ} (hi : Irrational θ) :
    BranchData read (step V θ) S (predicted (W θ) S) a c (fun j => |c j|) ↔ Offset H G :=
  (sample_iff h k hr hs a c hc θ).trans (tests_iff_offset h k hs hm hi)

theorem sample_references (h : Interpolation K H W) (k : Interpolation K G V)
    (hr : ReadLaw read) (hs : Sharp S) (hm : ScalarJointCommutant S)
    (a c : J → ℝ) (hc : ∀ j, c j ≠ 0) {θ : ℝ} (hi : Irrational θ)
    (hd : BranchData read (step V θ) S (predicted (W θ) S) a c (fun j => |c j|))
    (t : ℝ) (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    krausReport (referenceKraus (step W t) d) X =
    krausReport (referenceKraus (step V t) d) X :=
  all_references h k hs hm hi ((sample_iff h k hr hs a c hc θ).mp hd) t d X

/-- When a common endpoint isn't assumed, test at both times. Equal
trace then fixes the scalar. -/
theorem two_samples [Nonempty I] (hh : H.IsHermitian) (hg : G.IsHermitian)
    (hr : ReadLaw read) (hs : Sharp S) (hm : ScalarJointCommutant S)
    (a c : J → ℝ) (hc : ∀ j, c j ≠ 0) {θ : ℝ} (hi : Irrational θ)
    (ht : H.trace = G.trace)
    (h1 : BranchData read (step (path G) 1) S (predicted (path H 1) S) a c (fun j => |c j|))
    (hθ : BranchData read (step (path G) θ) S (predicted (path H θ) S) a c (fun j => |c j|)) :
    H = G :=
  identify_from_two hh hg hs hm hi ht
    ((sample_iff (path_step hh) (path_step hg) hr hs a c hc 1).mp h1)
    ((sample_iff (path_step hh) (path_step hg) hr hs a c hc θ).mp hθ)

theorem all_access (k : Interpolation L G V) (hr : ReadLaw read) (hs : Sharp S)
    (a c : J → ℝ) (hc : ∀ j, c j ≠ 0) (t : ℝ) :
    BranchData read (step V t) S (fun _ => Set.univ) a c (fun j => |c j|) := by
  rw [unitary_iff hr (step_tp k t) (step_implements k t) hs]
  exact fun j => ⟨hc j,full_access (predicted_effect (k.2.2.2.2.2.1 t) hs j)⟩

open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples

/-- Even knowing the trace and every optimized score at every time
does not replace a fixed test. Two qubit loops share the endpoint.
Restricting to the effects predicted by the zero generator at any
irrational time separates them. -/
theorem optimized_obstruction {r : (Fin 1 × Fin 2 × Fin 2 → ℂ) → ℝ} (hr : ReadLaw r)
    (a c : Bool → ℝ) (hc : ∀ j, c j ≠ 0) {θ : ℝ} (hi : Irrational θ) :
    let Z := (0 : Matrix (Fin 2) (Fin 2) ℂ)
    let R := rates 1
    Z ≠ R ∧ Z.trace = R.trace ∧ SameAt (path Z) (path R) 1 ∧
    (∀ t, BranchData r (step (path Z) t) qubitTests (fun _ => Set.univ) a c (fun j => |c j|)) ∧
    (∀ t, BranchData r (step (path R) t) qubitTests (fun _ => Set.univ) a c (fun j => |c j|)) ∧
    BranchData r (step (path Z) θ) qubitTests (predicted (path Z θ) qubitTests) a c (fun j => |c j|) ∧
    ¬ BranchData r (step (path R) θ) qubitTests (predicted (path Z θ) qubitTests) a c
      (fun j => |c j|) := by
  have hs : Sharp qubitTests :=
    ⟨qubitTests_hermitian,qubitTests_involution,qubitTests_positive_nonzero,
      qubitTests_negative_nonzero⟩
  have hz := zero_loop (I := Fin 2)
  have hl := rates_loop 1
  have ne := (rates_ne (n := 1) one_ne_zero).symm
  have he : (0 : Matrix (Fin 2) (Fin 2) ℂ).trace = (rates 1).trace := by simp [rates_trace]
  refine ⟨ne, he, fun X => (action_one hz X).trans (action_one hl X).symm,
    all_access hz hr hs a c hc,all_access hl hr hs a c hc,
    (sample_iff hz hz hr hs a c hc θ).mpr (tests_of_same hz hz hs (fun _ => rfl)),?_⟩
  intro bad
  exact ne (identify hz hl hs qubitTests_scalar_joint_commutant hi
    ((sample_iff hz hl hr hs a c hc θ).mp bad) he)

end
end RecognitionPhysics.Derivation.Quantum.AvailableEffects
