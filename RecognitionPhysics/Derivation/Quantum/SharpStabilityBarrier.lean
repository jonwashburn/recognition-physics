import RecognitionPhysics.Derivation.Quantum.ErasedDecision
import RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery

/-!
# No uniform stability from the scalar-commutant condition alone

A fixed qubit dephasing channel erases an orthogonal pair. Tilt the second
test toward the first. Every nonzero tilt in the stated range gives a
recovery-forcing pair for perfect discrimination. The dephasing channel's
deficit in guessing success is zero on the first test and exactly ε on
the second, even with unrestricted measurements.
-/

namespace RecognitionPhysics.Derivation.Quantum.SharpStabilityBarrier

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion SharpDephasing ErasedDecision Matrix
open scoped ComplexOrder

noncomputable section

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

def reflection (d b : ℝ) : Q := !![(d : ℂ), b; b, -d]

/-- For ε in (0, 1/2], the off-diagonal coefficient is strictly positive. -/
def tilt (ε : ℝ) : ℝ := Real.sqrt (1 - (1 - 2 * ε) ^ 2)

def tests (ε : ℝ) (j : Bool) : Q :=
  if j then reflection (1 - 2 * ε) (tilt ε) else reflection 1 0

def readout : Q := !![1, 0; 0, 0]

def channel : Bool → Q := dephase readout

private theorem refl_hermitian (d b : ℝ) : (reflection d b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflection, conjTranspose_apply]

private theorem refl_square (d b : ℝ) (h : d ^ 2 + b ^ 2 = 1) :
    reflection d b * reflection d b = 1 := by
  have hc : (d : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> linear_combination hc

private theorem traces (d b : ℝ) :
    (positiveProjection (reflection d b)).trace = 1 ∧
    (negativeProjection (reflection d b)).trace = 1 := by
  constructor <;> simp [positiveProjection, negativeProjection, reflection, Matrix.trace, Fin.sum_univ_two]
  <;> ring

private theorem offdiag_pos {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1 / 2) :
    0 < 1 - (1 - 2 * ε) ^ 2 := by
  nlinarith

theorem tests_sharp {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1 / 2) : Sharp (tests ε) := by
  have hb : (1 - 2 * ε) ^ 2 + tilt ε ^ 2 = 1 := by
    rw [tilt, Real.sq_sqrt (offdiag_pos hp hu).le]
    ring
  constructor
  · intro j
    cases j <;> apply refl_hermitian
  · intro j
    cases j
    · exact refl_square 1 0 (by norm_num)
    · exact refl_square _ _ hb
  · intro j hz
    have h : (positiveProjection (tests ε j)).trace = 1 := by
      cases j
      · exact (traces 1 0).1
      · exact (traces _ _).1
    simp [hz] at h
  · intro j hz
    have h : (negativeProjection (tests ε j)).trace = 1 := by
      cases j
      · exact (traces 1 0).2
      · exact (traces _ _).2
    simp [hz] at h

theorem tests_scalar {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1 / 2) :
    ScalarJointCommutant (tests ε) := by
  have hb : (tilt ε : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (offdiag_pos hp hu)).ne'
  have hfirst : tests ε false = qubitZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tests, reflection, qubitZ]
  have hsecond : tests ε true =
      ((1 - 2 * ε : ℝ) : ℂ) • qubitZ + (tilt ε : ℂ) • qubitX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tests, reflection, qubitZ, qubitX]
  intro G hG
  have hz := hG false
  rw [hfirst] at hz
  have hx := hG true
  rw [hsecond, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, hz, add_right_inj] at hx
  apply qubitTests_scalar_joint_commutant G
  intro j
  cases j
  · exact hz
  · exact smul_right_injective _ hb hx

private theorem readout_hermitian : readout.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [readout, conjTranspose_apply]

private theorem readout_square : readout * readout = readout := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [readout, Matrix.mul_apply, Fin.sum_univ_two]

theorem readout_effect : IsBinaryEffect readout := by
  have hh : (1 - readout).IsHermitian :=
    (isHermitian_one : (1 : Q).IsHermitian).sub readout_hermitian
  exact ⟨projection_posSemidef readout_hermitian readout_square,
    projection_posSemidef hh (complement_square readout_square)⟩

theorem channel_preserving : KrausTracePreserving channel :=
  dephase_preserving readout_hermitian readout_square

private theorem report (X : Q) :
    krausReport channel X = !![X 0 0, 0; 0, X 1 1] := by
  rw [channel, dephase_report readout_hermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> simp [readout]

theorem success_formula (d b : ℝ) (F : Q) :
    guessingSuccess channel (projectorState (positiveProjection (reflection d b)))
        (projectorState (negativeProjection (reflection d b))) F =
      (1 + d * ((F 0 0).re - (F 1 1).re)) / 2 := by
  unfold guessingSuccess effectProbability projectorState
  rw [(traces d b).1, (traces d b).2, inv_one, one_smul, one_smul, report, report]
  simp [positiveProjection, negativeProjection, reflection, Matrix.trace, Fin.sum_univ_two,
    Matrix.mul_apply, Complex.mul_re, Complex.mul_im]
  ring


private theorem optimum (available : Set Q) (ha : readout ∈ available)
    (a c d b : ℝ) (hd : 0 ≤ d) :
    IsGreatest (orientedScores available a c channel
      (projectorState (positiveProjection (reflection d b)))
      (projectorState (negativeProjection (reflection d b)))) (|c| * ((1 + d) / 2)) := by
  constructor
  · refine ⟨readout, ha, readout_effect, ?_⟩
    rw [orientedScore_eq, success_formula]
    simp [readout]
  · rintro _ ⟨F, _, hF, rfl⟩
    rw [orientedScore_eq, success_formula]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    have h₁ := (Complex.nonneg_iff.mp (hF.1.diag_nonneg (i := 1))).1
    have h₀ := (Complex.nonneg_iff.mp (hF.2.diag_nonneg (i := 0))).1
    simp only [sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re] at h₀
    have h : (F 0 0).re - (F 1 1).re ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_left h hd]

/-- Exact optima for both tests, including restricted measurement sets
containing the displayed readout. Negative contrasts are oriented as usual. -/
theorem exact_scores (available : Set Q) (ha : readout ∈ available) (a c : ℝ)
    {ε : ℝ} (hu : ε ≤ 1 / 2) (j : Bool) :
    IsGreatest (orientedScores available a c channel
      (projectorState (positiveProjection (tests ε j)))
      (projectorState (negativeProjection (tests ε j)))) (|c| * (if j then 1 - ε else 1)) := by
  cases j
  · simpa only [tests, Bool.false_eq_true, ↓reduceIte, show (1 + 1 : ℝ) / 2 = 1 by norm_num]
      using optimum available ha a c 1 0 (by norm_num)
  · simpa only [tests, ↓reduceIte, show (1 + (1 - 2 * ε)) / 2 = 1 - ε by ring]
      using optimum available ha a c (1 - 2 * ε) (tilt ε) (by linarith)

/-- No postprocessing map, even a nonlinear one, can reproduce the two
original probabilities of a single binary effect within error < 1/2. -/
theorem fixed_loss :
    ∃ X Y : Q, Pure X ∧ Pure Y ∧ X * Y = 0 ∧ IsBinaryEffect X ∧
      krausReport channel X = krausReport channel Y ∧
      ∀ R : Q → Q,
        1 / 2 ≤ |(X * R (krausReport channel X)).trace.re - (X * X).trace.re| ∨
        1 / 2 ≤ |(X * R (krausReport channel Y)).trace.re - (X * Y).trace.re| := by
  have hz : readout ≠ 0 := by
    intro h
    have he := congrArg (fun M : Q => M 0 0) h
    simp [readout] at he
  have ho : readout ≠ 1 := by
    intro h
    have he := congrArg (fun M : Q => M 1 1) h
    simp [readout] at he
  obtain ⟨X, Y, hx, hy, hxy, he⟩ := erased_pair readout_hermitian readout_square hz ho
  obtain ⟨h₁, h₂, h₃, h₄⟩ := best_decision hx hxy
  refine ⟨X, Y, hx, hy, hxy, ⟨h₁, h₂⟩, he, fun R => ?_⟩
  rw [h₃, h₄, channel, he, Complex.one_re, Complex.zero_re]
  rw [le_abs, le_abs]
  by_cases h : 1 / 2 ≤ (X * R (krausReport (dephase readout) Y)).trace.re
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (Or.inr (by linarith))

theorem channel_irreversible : ¬ FullRecoveryTarget channel := by
  obtain ⟨X, Y, _, _, _, _, _, h⟩ := fixed_loss
  rintro ⟨_, R, _, hr, _⟩
  have he := h (krausReport R)
  rw [hr, hr] at he
  norm_num at he


/-- The uncontrolled quantity is the choice of test pair. The input,
output, channel, number of tests, score scale and available set can all
be fixed. Both scores approach the ideal value, yet even the original
binary outcome probabilities cannot be recovered with error below 1/2. -/
theorem no_uniform_stability (available : Set Q) (ha : readout ∈ available)
    (a c : ℝ) (hc : c ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Bool → Q, Sharp S ∧ ScalarJointCommutant S ∧ ForcesRecovery S ∧
      KrausTracePreserving channel ∧ ¬ FullRecoveryTarget channel ∧
      (∀ j, ∃ v, IsGreatest (orientedScores available a c channel
        (projectorState (positiveProjection (S j)))
        (projectorState (negativeProjection (S j)))) v ∧ |c| - δ < v) ∧
      ∀ R : Q → Q, ∃ X F : Q, Pure X ∧ IsBinaryEffect F ∧
        1 / 2 ≤ |(F * R (krausReport channel X)).trace.re - (F * X).trace.re| := by
  have hc' := abs_pos.mpr hc
  let ε := min (δ / (2 * |c|)) (1 / 2)
  have hp : 0 < ε := lt_min (by positivity) (by norm_num)
  have hu : ε ≤ 1 / 2 := min_le_right _ _
  have he : ε * (2 * |c|) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hs := tests_sharp hp hu
  have hm := tests_scalar hp hu
  refine ⟨tests ε, hs, hm, (recovery_iff hs).mpr hm, channel_preserving,
    channel_irreversible, ?_, ?_⟩
  · intro j
    refine ⟨_, exact_scores available ha a c hu j, ?_⟩
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · intro R
    obtain ⟨X, Y, hx, hy, _, heff, _, h⟩ := fixed_loss
    rcases h R with hX | hY
    · exact ⟨X, X, hx, heff, hX⟩
    · exact ⟨Y, X, hy, heff, hY⟩

end

end RecognitionPhysics.Derivation.Quantum.SharpStabilityBarrier
