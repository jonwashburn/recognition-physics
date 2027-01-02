import RecognitionPhysics.Derivation.Quantum.QubitUpper

namespace RecognitionPhysics.Derivation.Quantum.QubitConstant

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate Matrix
open scoped Kronecker
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]

/-- The direction orthogonal to both observed axes. -/
def axis : Q := !![0, -Complex.I; Complex.I, 0]
def ground := positiveProjection axis
def excited := negativeProjection axis

private theorem axis_star : axis.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis]

private theorem axis_sq : axis * axis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axis, Matrix.mul_apply, Fin.sum_univ_two]

private theorem ground_star : groundᴴ = ground := (positiveProjection_hermitian axis_star).eq
private theorem excited_star : excitedᴴ = excited := (negativeProjection_hermitian axis_star).eq
private theorem ground_sq : ground * ground = ground := positiveProjection_idempotent axis_sq
private theorem excited_sq : excited * excited = excited := negativeProjection_idempotent axis_sq
private theorem complementary : ground + excited = (1 : Q) := projections_add axis

private theorem ground_excited : ground * excited = 0 := by
  rw [show excited = 1 - ground by rw [← complementary, add_sub_cancel_left],
    Matrix.mul_sub, Matrix.mul_one, ground_sq, sub_self]

private theorem excited_ground : excited * ground = 0 := by
  rw [show ground = 1 - excited by rw [← complementary, add_sub_cancel_right],
    Matrix.mul_sub, Matrix.mul_one, excited_sq, sub_self]

theorem ground_density : IsDensity ground := by
  refine ⟨projection_posSemidef ground_star ground_sq,?_⟩
  norm_num [ground, positiveProjection, axis, Matrix.trace, Fin.sum_univ_two]

theorem excited_density : IsDensity excited := by
  refine ⟨projection_posSemidef excited_star excited_sq,?_⟩
  norm_num [excited, negativeProjection, axis, Matrix.trace, Fin.sum_univ_two]

theorem ground_effect : IsBinaryEffect ground := by
  refine ⟨ground_density.1,?_⟩
  rw [← complementary, add_sub_cancel_left]
  exact excited_density.1

private theorem anti (j : Bool) : axis * qubitTests j = -(qubitTests j * axis) := by
  cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [qubitTests, qubitZ, qubitX, axis, Matrix.mul_apply, Fin.sum_univ_two]

private theorem swap (j : Bool) :
    ground * qubitTests j = qubitTests j * excited ∧
    excited * qubitTests j = qubitTests j * ground := by
  unfold ground excited positiveProjection negativeProjection
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, anti]
  simp [sub_eq_add_neg]


def stay (q : ℝ) := ground + q • excited
def jump := qubitZ * excited

private theorem stay_star (q : ℝ) : (stay q)ᴴ = stay q := by
  simp only [stay, conjTranspose_add, conjTranspose_smul, star_trivial,
    ground_star, excited_star]

private theorem stay_sq (q : ℝ) : stay q * stay q = ground + (q * q) • excited := by
  simp only [stay, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ground_sq, excited_sq, ground_excited, excited_ground, smul_zero, zero_add,
    add_zero, smul_smul]

private theorem z_star : qubitZᴴ = qubitZ := (qubitTests_hermitian false).eq
private theorem z_sq : qubitZ * qubitZ = (1 : Q) := qubitTests_involution false

private theorem jump_sq : jumpᴴ * jump = excited := by
  rw [jump, conjTranspose_mul, excited_star, z_star, Matrix.mul_assoc,
    ← Matrix.mul_assoc qubitZ, z_sq, Matrix.one_mul, excited_sq]

private theorem jump_range : jump * jumpᴴ = ground := by
  have hs : qubitZ * excited = ground * qubitZ := (swap false).1.symm
  rw [jump, conjTranspose_mul, excited_star, z_star,
    ← Matrix.mul_assoc, Matrix.mul_assoc qubitZ, excited_sq, hs, Matrix.mul_assoc, z_sq,
    Matrix.mul_one]

/-- Loss of the excited state into the ground state with probability
1 − q². The Z and X expectations both contract by the factor q. -/
def damp (q : ℝ) (b : Bool) : Q :=
  if b then Real.sqrt (1 - q * q) • jump else stay q

theorem damp_tp {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) : KrausTracePreserving (damp q) := by
  have hh : 0 ≤ 1 - q * q := by nlinarith
  simp only [KrausTracePreserving, Fintype.sum_bool, damp, Bool.false_eq_true,
    ↓reduceIte, conjTranspose_smul, star_trivial, stay_star, stay_sq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, jump_sq, Real.mul_self_sqrt hh]
  calc
    _ = ground + excited := by module
    _ = _ := complementary

theorem damp_formula {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (X : Q) :
    krausReport (damp q) X =
      (1 - q * q) • (jump * X * jumpᴴ) + stay q * X * stay q := by
  have hh : 0 ≤ 1 - q * q := by nlinarith
  simp only [krausReport, Fintype.sum_bool, damp, Bool.false_eq_true, ↓reduceIte,
    conjTranspose_smul, star_trivial, stay_star, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt hh]


theorem damp_ground {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    krausReport (damp q) ground = ground := by
  rw [damp_formula hq hu]
  have hj : jump * ground = 0 := by rw [jump, Matrix.mul_assoc, excited_ground, Matrix.mul_zero]
  simp only [hj, stay, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ground_sq, ground_excited, excited_ground, smul_zero, zero_add, add_zero, Matrix.zero_mul]

theorem damp_excited {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    krausReport (damp q) excited = (1 - q * q) • ground + (q * q) • excited := by
  rw [damp_formula hq hu, show jump * excited = jump by rw [jump, Matrix.mul_assoc, excited_sq],
    jump_range]
  simp only [stay, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    excited_sq, ground_excited, excited_ground, smul_zero, zero_add, smul_smul]

theorem damp_tests {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (j : Bool) :
    krausReport (damp q) (qubitTests j) = q • qubitTests j := by
  have hj : jump * qubitTests j * jumpᴴ = 0 := by
    rw [jump, conjTranspose_mul, excited_star, ← Matrix.mul_assoc,
      Matrix.mul_assoc qubitZ excited, (swap j).2, Matrix.mul_assoc qubitZ (_ * ground) excited,
      Matrix.mul_assoc _ ground excited,
      ground_excited, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul]
  rw [damp_formula hq hu, hj, smul_zero, zero_add]
  calc
    _ = q • (qubitTests j * (ground + excited)) := by
      simp only [stay, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        (swap j).1, (swap j).2, Matrix.mul_assoc, ground_sq, excited_sq, ground_excited,
        excited_ground, Matrix.mul_zero, smul_zero, zero_add, add_zero]
      module
    _ = _ := by rw [complementary, Matrix.mul_one]


def readout (j : Bool) := positiveProjection (qubitTests j)
def other (j : Bool) := negativeProjection (qubitTests j)

theorem readout_density (j : Bool) : IsDensity (readout j) := by
  refine ⟨projection_posSemidef (positiveProjection_hermitian (tests_sharp.hermitian j))
    (positiveProjection_idempotent (tests_sharp.involution j)),?_⟩
  cases j <;> norm_num [readout, positiveProjection, qubitTests, qubitX, qubitZ,
    Matrix.trace, Fin.sum_univ_two]

theorem other_density (j : Bool) : IsDensity (other j) := by
  refine ⟨projection_posSemidef (negativeProjection_hermitian (tests_sharp.hermitian j))
    (negativeProjection_idempotent (tests_sharp.involution j)),?_⟩
  cases j <;> norm_num [other, negativeProjection, qubitTests, qubitX, qubitZ,
    Matrix.trace, Fin.sum_univ_two]

theorem readout_effect (j : Bool) : IsBinaryEffect (readout j) := by
  have he : 1 - readout j = other j := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (projections_add _).symm
  exact ⟨(readout_density j).1, by rw [he]; exact (other_density j).1⟩

private theorem success {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (j : Bool) (F : Q) :
    guessingSuccess (damp q) (readout j) (other j) F =
      (1 + q * (F * qubitTests j).trace.re) / 2 := by
  have hs : krausReport (damp q) (readout j) - krausReport (damp q) (other j) =
      q • qubitTests j := by
    rw [← damp_tests hq hu j, ← projections_sub (qubitTests j)]
    simp only [readout, other, krausReport, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  have he := congrArg (fun X : Q => (F * X).trace.re) hs
  simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul] at he
  rw [guessingSuccess, effectProbability_complement _ (damp_tp hq hu) (other_density j).2]
  unfold effectProbability
  linarith only [he]


/-- Both fixed tests have optimal success (1+q)/2. In particular, the
sum of the two contrast-normalized deficits is 1−q. -/
theorem damp_scores {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (j : Bool)
    (available : Set Q) (ha : readout j ∈ available) (a c : ℝ) :
    IsGreatest (orientedScores available a c (damp q)
      (projectorState (positiveProjection (qubitTests j)))
      (projectorState (negativeProjection (qubitTests j)))) (|c| * ((1 + q) / 2)) := by
  change IsGreatest (orientedScores available a c (damp q)
    (projectorState (readout j)) (projectorState (other j))) _
  simp only [projectorState, (readout_density j).2, (other_density j).2, inv_one, one_smul]
  constructor
  · refine ⟨readout j, ha, readout_effect j, ?_⟩
    have hr : readout j * qubitTests j = readout j := by
      unfold readout positiveProjection
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, tests_sharp.involution j, add_comm]
    rw [orientedScore_eq, success hq hu, hr, (readout_density j).2, Complex.one_re, mul_one]
  · rintro v ⟨F,_,hf,rfl⟩
    rw [orientedScore_eq, success hq hu]
    have hp := (Complex.nonneg_iff.mp
      (trace_mul_posSemidef_nonneg hf.2 (readout_density j).1)).1
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, (readout_density j).2,
      Complex.sub_re, Complex.one_re] at hp
    have hm := (Complex.nonneg_iff.mp
      (trace_mul_posSemidef_nonneg hf.1 (other_density j).1)).1
    have he : (F * qubitTests j).trace.re ≤ 1 := by
      rw [show qubitTests j = readout j - other j from (projections_sub _).symm,
        Matrix.mul_sub, trace_sub, Complex.sub_re]
      linarith only [hp,hm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left he hq]


omit [DecidableEq A] in
private theorem effect_mix (R : A → Q) (F X Y : Q) (p : ℝ) :
    effectProbability R ((1-p) • X + p • Y) F =
      (1-p) * effectProbability R X F + p * effectProbability R Y F := by
  simp only [effectProbability, krausReport, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum,
    trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

omit [DecidableEq A] in
/-- A decoder nearly correct on the ground state must assign appreciable
ground probability to the decoded excited state. One of the two states
therefore witnesses at least this much error on the same binary event. -/
theorem damping_floor {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (R : A → Q)
    (hr : KrausTracePreserving R) :
    ∃ X : Q, IsDensity X ∧
      (1-q*q)/(2-q*q) ≤
        |(ground * krausReport R (krausReport (damp q) X)).trace.re -
          (ground * X).trace.re| := by
  let t := (1-q*q)/(2-q*q)
  have hn : 0 ≤ 1-q*q := by nlinarith
  have he : (1-q*q)*(1-t) = t := by
    have hd : 2-q*q ≠ 0 := by linarith
    have ht : t * (2-q*q) = 1-q*q := div_mul_cancel₀ _ hd
    linarith only [ht]
  by_cases h : t ≤ |effectProbability R ground ground - 1|
  · refine ⟨ground,ground_density,?_⟩
    rw [damp_ground hq hu, ground_sq, ground_density.2, Complex.one_re]
    exact h
  · refine ⟨excited,excited_density,?_⟩
    rw [damp_excited hq hu, ground_excited, trace_zero, Complex.zero_re, sub_zero]
    change t ≤ |effectProbability R ((1-q*q) • ground + (q*q) • excited) ground|
    apply le_trans _ (le_abs_self _)
    rw [effect_mix]
    have hw : 1-t ≤ effectProbability R ground ground := by
      linarith only [(abs_lt.mp (not_le.mp h)).1]
    have hz := (effectProbability_bounds R hr excited_density ground_effect).1
    linarith only [he, mul_le_mul_of_nonneg_left hw hn, mul_nonneg (mul_self_nonneg q) hz]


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

private theorem lift_report (R : A → Q) (X : Q) :
    krausReport (referenceKraus R 1) (liftOne X) = liftOne (krausReport R X) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  exact congrFun (congrFun (reference_slice R 1 (liftOne X) r s) i) j

private theorem lift_event (F X : Q) :
    (liftOne F * liftOne X).trace = (F * X).trace := by
  simp [liftOne, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]


/-- The lower bound applies already at reference dimension one, and
hence to every decoder satisfying the joint-state recovery criterion. -/
theorem recovery_floor {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (R : A → Q)
    {t : ℝ} (h : Recovers (damp q) R t) : (1-q*q)/(2-q*q) ≤ t := by
  obtain ⟨X,hx,hl⟩ := damping_floor hq hu R h.1
  have hh := h.2 1 (liftOne X) ⟨hx.1.submatrix _,by rw [lift_trace,hx.2]⟩
    (liftOne ground) (lift_effect ground ground_effect)
  rw [lift_report, lift_report, lift_event, lift_event] at hh
  exact hl.trans hh

end
end RecognitionPhysics.Derivation.Quantum.QubitConstant
