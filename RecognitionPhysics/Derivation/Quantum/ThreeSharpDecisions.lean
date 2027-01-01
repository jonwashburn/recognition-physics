import RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples

open RecognitionPhysics.Consciousness
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open scoped BigOperators Matrix

namespace RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions

noncomputable section

variable {n : ℕ} [NeZero n]

/-- A reflection of the cyclic list of basis vectors about the offset `a`. -/
def reflection (a : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j => if i + j = a then 1 else 0

/-- Distinguish the first basis vector from all the others. -/
def marker (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 else -1

omit [NeZero n] in
theorem reflection_hermitian (a : ZMod n) : (reflection a).IsHermitian := by
  ext i j
  simp [reflection, Matrix.conjTranspose_apply, add_comm j i]

theorem mul_reflection (G : Matrix (ZMod n) (ZMod n) ℂ) (a i j : ZMod n) :
    (G * reflection a) i j = G i (a - j) := by
  simp [Matrix.mul_apply, reflection, ← eq_sub_iff_add_eq, mul_ite]

theorem reflection_mul (G : Matrix (ZMod n) (ZMod n) ℂ) (a i j : ZMod n) :
    (reflection a * G) i j = G (a - i) j := by
  simp [Matrix.mul_apply, reflection, ← eq_sub_iff_add_eq', ite_mul]

theorem reflection_involution (a : ZMod n) : reflection a * reflection a = 1 := by
  ext i j
  rw [mul_reflection, Matrix.one_apply]
  have h : i + (a - j) = a ↔ i = j := by rw [← eq_sub_iff_add_eq, sub_sub_cancel]
  simp [reflection, h]

omit [NeZero n] in
theorem marker_hermitian : (marker n).IsHermitian := by
  rw [Matrix.IsHermitian, marker, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [h]

theorem marker_involution : marker n * marker n = 1 := by
  ext i j
  rw [marker, Matrix.diagonal_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    by_cases hz : i = 0 <;> simp [hz]
  · simp [h]

/-- Two reflections generate the unit shift. Commuting with them makes every
row a cyclic translate of row zero. -/
theorem translation {G : Matrix (ZMod n) (ZMod n) ℂ}
    (h₀ : G * reflection 0 = reflection 0 * G)
    (h₁ : G * reflection 1 = reflection 1 * G) (i j t : ZMod n) :
    G (i + t) (j + t) = G i j := by
  have flip (a : ZMod n) (h : G * reflection a = reflection a * G) (x y : ZMod n) :
      G (a - x) (a - y) = G x y := by
    have e := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M x (a - y)) h
    simpa only [mul_reflection, reflection_mul, sub_sub_cancel] using e.symm
  have step (x y : ZMod n) : G (x + 1) (y + 1) = G x y := by
    rw [← flip 0 h₀ x y, ← flip 1 h₁ (0 - x) (0 - y)]
    simp only [sub_sub_eq_add_sub, sub_zero, add_comm (1 : ZMod n)]
  have shift (k : ℕ) : G (i + k) (j + k) = G i j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, ← add_assoc, step, ih]
  simpa only [ZMod.natCast_zmod_val] using shift t.val

theorem marker_row {G : Matrix (ZMod n) (ZMod n) ℂ}
    (h : G * marker n = marker n * G) (j : ZMod n) (hj : j ≠ 0) : G 0 j = 0 := by
  have e := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M 0 j) h
  simp [marker, Matrix.diagonal_mul, Matrix.mul_diagonal, hj] at e
  have h2 : (2 : ℂ) * G 0 j = 0 := by linear_combination -e
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

def tests (n : ℕ) : Fin 3 → Matrix (ZMod n) (ZMod n) ℂ :=
  ![reflection 0, reflection 1, marker n]

theorem tests_scalar_joint_commutant : ScalarJointCommutant (tests n) := by
  intro G h
  have h₀ : G * reflection 0 = reflection 0 * G := h 0
  have h₁ : G * reflection 1 = reflection 1 * G := h 1
  have hm : G * marker n = marker n * G := h 2
  refine ⟨G 0 0, ?_⟩
  ext i j
  rw [← translation h₀ h₁ i j (-i), add_neg_cancel, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
  · have hj : j + -i ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (Ne.symm hij)
    simp [hij, marker_row hm _ hj]

omit [NeZero n] in
theorem tests_hermitian (j : Fin 3) : (tests n j).IsHermitian := by
  fin_cases j
  · exact reflection_hermitian _
  · exact reflection_hermitian _
  · exact marker_hermitian

theorem tests_involution (j : Fin 3) : tests n j * tests n j = 1 := by
  fin_cases j
  · exact reflection_involution _
  · exact reflection_involution _
  · exact marker_involution

omit [NeZero n] in
theorem reflection_nonzero {a i j : ZMod n} (hne : i ≠ j) (ha : i + j = a) :
    positiveProjection (reflection a) ≠ 0 ∧ negativeProjection (reflection a) ≠ 0 := by
  constructor <;> intro h <;>
    have hh := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M i j) h <;>
    norm_num [positiveProjection, negativeProjection, reflection, Matrix.one_apply, hne, ha] at hh

omit [NeZero n] in
theorem tests_nonzero (hn : 3 ≤ n) (j : Fin 3) :
    positiveProjection (tests n j) ≠ 0 ∧ negativeProjection (tests n j) ≠ 0 := by
  have h2 : (2 : ZMod n) ≠ 0 := by
    have h : (↑(2 : ℕ) : ZMod n).val = 2 := ZMod.val_natCast_of_lt hn
    norm_num at h
    intro H
    rw [H, ZMod.val_zero] at h
    omega
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro he
    exact h2 (by rw [one_add_one_eq_two.symm, he, add_zero])
  have hs : (1 : ZMod n) ≠ -1 := by
    intro he
    exact h2 (by rw [← one_add_one_eq_two]; exact (congrArg (· + (1 : ZMod n)) he).trans (neg_add_cancel _))
  fin_cases j
  · exact reflection_nonzero hs (add_neg_cancel _)
  · exact reflection_nonzero h1 (add_zero _)
  · change positiveProjection (marker n) ≠ 0 ∧ negativeProjection (marker n) ≠ 0
    constructor
    · intro h
      have e := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M 0 0) h
      norm_num [positiveProjection, marker] at e
    · intro h
      have e := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M 1 1) h
      norm_num [negativeProjection, marker, h1] at e

/-- Every complex carrier of dimension at least three admits three fixed binary
decisions whose perfect preservation by a trace-preserving Kraus map forces a
single recovery valid even with an arbitrary finite reference system. -/
theorem three_decisions_fullRecovery
    (hn : 3 ≤ n) {O A : Type*} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (K : A → Matrix O (ZMod n) ℂ) (htp : KrausTracePreserving K)
    (hdec : PerfectSharpDecisions K (tests n)) : FullRecoveryTarget K :=
  ConsequentialDecisionRecovery.sharp_decision_recovery K 0 htp (tests n)
    tests_hermitian tests_involution
    (fun j => (tests_nonzero hn j).1) (fun j => (tests_nonzero hn j).2)
    tests_scalar_joint_commutant hdec

end
end RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions
