import RecognitionPhysics.Derivation.Quantum.SharpCriterion
import RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery

namespace RecognitionPhysics.Derivation.Quantum.SharpOrder

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {A : Type} [Fintype A]

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

/-- A fixed pair of tests. Only the channel parameter will change. -/
theorem sharp : Sharp qubitTests :=
  ⟨qubitTests_hermitian,qubitTests_involution,
   qubitTests_positive_nonzero,qubitTests_negative_nonzero⟩

theorem exact_forcing : ForcesRecovery qubitTests :=
  (recovery_iff sharp).mpr qubitTests_scalar_joint_commutant

/-- Apply the phase reversal Z with probability p. -/
def channel (p : ℝ) (b : Bool) : Q :=
  if b then Real.sqrt p • qubitZ else Real.sqrt (1 - p) • (1 : Q)

private theorem z_star : qubitZᴴ = qubitZ := (qubitTests_hermitian false).eq
private theorem z_sq : qubitZ * qubitZ = (1 : Q) := qubitTests_involution false

theorem channel_tp {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    KrausTracePreserving (channel p) := by
  simp only [KrausTracePreserving, Fintype.sum_bool, channel, Bool.false_eq_true,
    ↓reduceIte, conjTranspose_smul, star_trivial, z_star, conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, z_sq, Matrix.one_mul,
    Real.mul_self_sqrt h₀, Real.mul_self_sqrt (sub_nonneg.mpr h₁)]
  module

theorem channel_formula {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (X : Q) :
    krausReport (channel p) X = (1 - p) • X + p • (qubitZ * X * qubitZ) := by
  simp only [krausReport, Fintype.sum_bool, channel, Bool.false_eq_true, ↓reduceIte,
    conjTranspose_smul, star_trivial, z_star, conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
    Real.mul_self_sqrt h₀, Real.mul_self_sqrt (sub_nonneg.mpr h₁), add_comm]

def plus (j : Bool) := positiveProjection (qubitTests j)
def minus (j : Bool) := negativeProjection (qubitTests j)

theorem plus_trace (j : Bool) : (plus j).trace = 1 := by
  cases j <;> norm_num [plus, positiveProjection, qubitTests, qubitX, qubitZ,
    Matrix.trace, Fin.sum_univ_two]

theorem minus_trace (j : Bool) : (minus j).trace = 1 := by
  cases j <;> norm_num [minus, negativeProjection, qubitTests, qubitX, qubitZ,
    Matrix.trace, Fin.sum_univ_two]


theorem plus_density (j : Bool) : IsDensity (plus j) :=
  ⟨projection_posSemidef (positiveProjection_hermitian (sharp.hermitian j))
    (positiveProjection_idempotent (sharp.involution j)), plus_trace j⟩

theorem minus_density (j : Bool) : IsDensity (minus j) :=
  ⟨projection_posSemidef (negativeProjection_hermitian (sharp.hermitian j))
    (negativeProjection_idempotent (sharp.involution j)), minus_trace j⟩

theorem plus_effect (j : Bool) : IsBinaryEffect (plus j) := by
  have h : 1 - plus j = minus j := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (projections_add _).symm
  exact ⟨(plus_density j).1, by rw [h]; exact (minus_density j).1⟩

private theorem plus_plus (j : Bool) : plus j * plus j = plus j :=
  positiveProjection_idempotent (sharp.involution j)

private theorem plus_minus (j : Bool) : plus j * minus j = 0 := by
  have h : minus j = 1 - plus j := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact projections_add _
  rw [h, Matrix.mul_sub, Matrix.mul_one, plus_plus, sub_self]

private theorem permutes (j : Bool) :
    qubitZ * plus j * qubitZ = (if j then minus j else plus j) ∧
    qubitZ * minus j * qubitZ = (if j then plus j else minus j) := by
  cases j <;> constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [plus, minus, positiveProjection, negativeProjection, qubitTests,
      qubitX, qubitZ]

private theorem channel_pair {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (j : Bool) :
    let r := if j then p else 0
    krausReport (channel p) (plus j) = (1 - r) • plus j + r • minus j ∧
    krausReport (channel p) (minus j) = (1 - r) • minus j + r • plus j := by
  rw [channel_formula h₀ h₁, channel_formula h₀ h₁, (permutes j).1, (permutes j).2]
  cases j <;> simp
  constructor <;> module

private theorem effect_bounds (X F : Q) (hx : IsDensity X) (hf : IsBinaryEffect F) :
    0 ≤ (F * X).trace.re ∧ (F * X).trace.re ≤ 1 := by
  have h := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.2 hx.1)).1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hx.2, Complex.sub_re, Complex.one_re] at h
  exact ⟨(Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.1 hx.1)).1, sub_nonneg.mp h⟩


private theorem success_formula {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (j : Bool) (F : Q) :
    guessingSuccess (channel p) (plus j) (minus j) F =
      (1 + (1 - 2 * (if j then p else 0)) *
        ((F * plus j).trace.re - (F * minus j).trace.re)) / 2 := by
  rw [guessingSuccess, effectProbability_complement _ (channel_tp h₀ h₁) (minus_trace j)]
  simp only [effectProbability, (channel_pair h₀ h₁ j).1, (channel_pair h₀ h₁ j).2,
    Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul]
  ring

/-- The exact best oriented scores. Each maximizing effect is available
in the full set and in any restricted set containing the two readouts. -/
theorem score_maximum {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 2)
    (available : Set Q) (ha : ∀ j, plus j ∈ available) (a c : ℝ) (j : Bool) :
    IsGreatest (orientedScores available a c (channel p)
      (projectorState (positiveProjection (qubitTests j)))
      (projectorState (negativeProjection (qubitTests j))))
      (|c| * (1 - if j then p else 0)) := by
  have hp : p ≤ 1 := by linarith
  change IsGreatest (orientedScores available a c (channel p)
    (projectorState (plus j)) (projectorState (minus j))) _
  simp only [projectorState, plus_trace, minus_trace, inv_one, one_smul]
  constructor
  · refine ⟨plus j, ha j, plus_effect j, ?_⟩
    rw [orientedScore_eq, success_formula h₀ hp, plus_plus, plus_minus, plus_trace,
      trace_zero, Complex.zero_re, Complex.one_re]
    ring
  · rintro v ⟨F,_,hf,rfl⟩
    rw [orientedScore_eq, success_formula h₀ hp]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have htop := (effect_bounds _ _ (plus_density j) hf).2
    have hbot := (effect_bounds _ _ (minus_density j) hf).1
    have h : 0 ≤ 1 - 2 * (if j then p else 0) := by split <;> linarith
    linarith only [mul_le_mul_of_nonneg_left (sub_le_sub htop hbot) h]


private theorem effect_mix (R : A → Q) (F X Y : Q) (p : ℝ) :
    effectProbability R ((1-p) • X + p • Y) F =
      (1-p) * effectProbability R X F + p * effectProbability R Y F := by
  simp only [effectProbability, krausReport, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum,
    trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

/-- Every trace-preserving decoder misses a probability by at least p
on one of the two X eigenstates. No reference system is needed. -/
theorem lower_bound {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 2)
    (R : A → Q) (hr : KrausTracePreserving R) :
    ∃ X F : Q, IsDensity X ∧ IsBinaryEffect F ∧
      p ≤ |(F * krausReport R (krausReport (channel p) X)).trace.re - (F * X).trace.re| := by
  have hp : p ≤ 1 := by linarith
  have h := channel_pair h₀ hp true
  have hu := (effectProbability_bounds R hr (plus_density true) (plus_effect true)).2
  have hl := (effectProbability_bounds R hr (minus_density true) (plus_effect true)).1
  have hd := mul_le_mul_of_nonneg_left (sub_le_sub hu hl)
    (show 0 ≤ 1 - 2 * p by linarith)
  by_cases he : p ≤ |effectProbability R (krausReport (channel p) (plus true)) (plus true) - 1|
  · refine ⟨plus true, plus true, plus_density true, plus_effect true, ?_⟩
    rw [plus_plus, plus_trace, Complex.one_re]
    exact he
  · refine ⟨minus true, plus true, minus_density true, plus_effect true, ?_⟩
    rw [plus_minus, trace_zero, Complex.zero_re, sub_zero]
    change p ≤ |effectProbability R (krausReport (channel p) (minus true)) (plus true)|
    apply le_trans _ (le_abs_self _)
    rw [h.1, effect_mix] at he
    rw [h.2, effect_mix]
    simp only [↓reduceIte] at he ⊢
    linarith only [hd, (abs_lt.mp (not_le.mp he)).1]


def phase (_ : Unit) : Q := qubitZ

theorem phase_tp : KrausTracePreserving phase := by
  simp [KrausTracePreserving, phase, z_star, z_sq]

private theorem joint_formula {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (d : ℕ) (X : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ) :
    krausReport (referenceKraus (channel p) d) X =
      (1-p) • X + p • krausReport (referenceKraus phase d) X := by
  ext ⟨i,r⟩ ⟨k,s⟩
  have hh := reference_slice (channel p) d X r s
  rw [channel_formula h₀ h₁] at hh
  have hz := reference_slice phase d X r s
  have hc := congrFun (congrFun hh i) k
  have hp := congrFun (congrFun hz i) k
  have hphase (Y : Q) : krausReport phase Y = qubitZ * Y * qubitZ := by
    simp [krausReport, phase, z_star]
  rw [hphase] at hp
  simp only [Matrix.add_apply, Matrix.smul_apply] at hc ⊢
  simpa only [hp] using hc


def identityDecoder (_ : Unit) : Q := 1

theorem identity_tp : KrausTracePreserving identityDecoder := by
  simp [KrausTracePreserving, identityDecoder]

/-- The identity decoder attains error at most p on every finite
reference, every normalized joint state and every binary effect. -/
theorem upper_bound {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (d : ℕ) (X F : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ)
    (hx : IsDensity X) (hf : IsBinaryEffect F) :
    |(F * krausReport (referenceKraus identityDecoder d)
      (krausReport (referenceKraus (channel p) d) X)).trace.re - (F * X).trace.re| ≤ p := by
  have he (Y : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ) :
      krausReport (referenceKraus identityDecoder d) Y = Y := by
    simp [krausReport, referenceKraus, identityDecoder, Matrix.kronecker]
  have hz := effectProbability_bounds _ (referenceKraus_complete _ phase_tp d) hx hf
  have hi := effectProbability_bounds _ (referenceKraus_complete _ identity_tp d) hx hf
  unfold effectProbability at hz hi
  rw [he] at hi
  rw [he, joint_formula h₀ h₁, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re,
    Complex.smul_re, smul_eq_mul, smul_eq_mul]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left (sub_le_sub hi.2 hz.1) h₀],
    by linarith only [mul_le_mul_of_nonneg_left (sub_le_sub hz.2 hi.1) h₀]⟩


private def liftOne (X : Q) := X.submatrix
  (fun x : Fin 2 × Fin 1 => x.1) (fun x : Fin 2 × Fin 1 => x.1)

private theorem lift_trace (X : Q) : (liftOne X).trace = X.trace := by
  simp [liftOne, Matrix.trace, Fintype.sum_prod_type]

private theorem lift_effect (F : Q) (hf : IsBinaryEffect F) : IsBinaryEffect (liftOne F) := by
  have hh : 1 - liftOne F = liftOne (1 - F) := by
    ext ⟨i,r⟩ ⟨j,s⟩
    simp [liftOne, Matrix.one_apply, Subsingleton.elim r s]
  rw [IsBinaryEffect, hh]
  exact ⟨hf.1.submatrix _,hf.2.submatrix _⟩

private theorem lift_report [DecidableEq A] (R : A → Q) (X : Q) :
    krausReport (referenceKraus R 1) (liftOne X) = liftOne (krausReport R X) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  exact congrFun (congrFun (reference_slice R 1 (liftOne X) r s) i) j

private theorem lift_event (F X : Q) :
    (liftOne F * liftOne X).trace = (F * X).trace := by
  simp [liftOne, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

/-- All uniform bounds achievable by one finite trace-preserving decoder.
The reference, input and event are chosen after that decoder. -/
def achievable (p : ℝ) : Set ℝ :=
  {t | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (R : A → Q),
    KrausTracePreserving R ∧
    ∀ (d : ℕ) (X F : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ),
      IsDensity X → IsBinaryEffect F →
      |(F * krausReport (referenceKraus R d)
        (krausReport (referenceKraus (channel p) d) X)).trace.re - (F * X).trace.re| ≤ t}

/-- Exact minimax recovery error over all finite references for the
phase-reversal mixture. The identity decoder is optimal in this metric. -/
theorem least_error {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 2) :
    IsLeast (achievable p) p := by
  refine ⟨⟨Unit,inferInstance,inferInstance,identityDecoder,identity_tp,
    upper_bound h₀ (by linarith)⟩, ?_⟩
  rintro t ⟨A,fa,ea,R,hr,ht⟩
  obtain ⟨X,F,hx,hf,hl⟩ := lower_bound h₀ h₁ R hr
  have h := ht 1 (liftOne X) (liftOne F)
    ⟨hx.1.submatrix _,by rw [lift_trace, hx.2]⟩ (lift_effect F hf)
  rw [lift_report, lift_report, lift_event, lift_event] at h
  exact hl.trans h


/-- For fixed X,Z tests and fixed nonzero contrast, the sum of normalized
score deficits equals the best possible uniform recovery error. -/
theorem exact_order {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 2)
    (available : Set Q) (ha : ∀ j, plus j ∈ available) (a c : ℝ) (hc : c ≠ 0) :
    Sharp qubitTests ∧ ScalarJointCommutant qubitTests ∧
    KrausTracePreserving (channel p) ∧
    ∃ s : Bool → ℝ,
      (∀ j, IsGreatest (orientedScores available a c (channel p)
        (projectorState (positiveProjection (qubitTests j)))
        (projectorState (negativeProjection (qubitTests j)))) (s j)) ∧
      (∑ j, (1 - s j / |c|)) = p ∧ IsLeast (achievable p) p := by
  refine ⟨sharp,qubitTests_scalar_joint_commutant,channel_tp h₀ (by linarith),
    fun j => |c| * (1 - if j then p else 0),
    score_maximum h₀ h₁ available ha a c, ?_,least_error h₀ h₁⟩
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp [abs_ne_zero.mpr hc]
  ring

end
end RecognitionPhysics.Derivation.Quantum.SharpOrder

