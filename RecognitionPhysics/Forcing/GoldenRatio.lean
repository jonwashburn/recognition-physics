import Mathlib

/-!
# The golden ratio is the unique self-similar scale

Take a sequence of positive levels in which each step multiplies by the same
factor `r`, so the levels are `1, r, r ^ 2, ...`. Suppose one level equals the
sum of the two before it. Those two conditions leave one possible value of `r`:
the golden ratio `φ = (1 + √5) / 2`.

## What is assumed and what is proved

The premise is explicit. `GeometricScaleSequence.IsClosed` says that the first
two levels add up to the third, which for a geometric sequence reads
`1 + r = r ^ 2`. The module does not derive that premise; it records what
follows from it:

* `closure_forces_golden_equation`: additive closure gives `r ^ 2 = r + 1`.
* `level_closure_iff`: closure at any one level `n` is the same condition as
  closure at level `0`, so nothing depends on where the recurrence is read.
* `golden_constraint_unique`: `r ^ 2 = r + 1` has exactly one positive root.
* `self_similar_ratio_eq_phi`: the ratio of every self-similar structure is `φ`.
* `goldenSelfSimilar`: the structure exists, so the statements are not empty.
* `existsUnique_golden_ratio`: existence and uniqueness in one statement.
-/

namespace RecognitionPhysics
namespace Forcing
namespace GoldenRatio

open Real

/-! ## The golden ratio -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- `φ` satisfies the golden equation `φ ^ 2 = φ + 1`. -/
theorem phi_equation : φ^2 = φ + 1 := by
  simp only [φ, sq]
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5
  field_simp
  nlinarith [Real.sq_sqrt h5, sq_nonneg (Real.sqrt 5)]

/-- `φ` is positive. -/
theorem phi_pos : 0 < φ := by
  simp only [φ]
  have h5 : Real.sqrt 5 > 2 := by
    have h4 : (4 : ℝ) < 5 := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt 5 > Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) h4
      _ = 2 := hsqrt4
  linarith

/-- `φ > 1`. -/
theorem phi_gt_one : φ > 1 := by
  simp only [φ]
  have h5 : Real.sqrt 5 > 2 := by
    have h4 : (4 : ℝ) < 5 := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt 5 > Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) h4
      _ = 2 := hsqrt4
  linarith

/-- `φ ≠ 1`. -/
theorem phi_ne_one : φ ≠ 1 := ne_of_gt phi_gt_one

/-- `φ < 2`. -/
theorem phi_lt_two : φ < 2 := by
  simp only [φ]
  have h5 : Real.sqrt 5 < 3 := by
    have h9 : (5 : ℝ) < 9 := by norm_num
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (3 : ℝ) ≥ 0)]
    calc Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) h9
      _ = 3 := hsqrt9
  linarith

/-- `φ > 1.618`. -/
theorem phi_gt_onePointSixOneEight : φ > (1.618 : ℝ) := by
  simp only [φ]
  have h5 : Real.sqrt 5 > (2.236 : ℝ) := by
    have h : (2.236 : ℝ)^2 < 5 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

/-- `φ < 1.619`. -/
theorem phi_lt_onePointSixOneNine : φ < (1.619 : ℝ) := by
  simp only [φ]
  have h5 : Real.sqrt 5 < (2.238 : ℝ) := by
    have h : (5 : ℝ) < (2.238 : ℝ)^2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.238)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

/-- `φ⁻¹ = φ - 1`. -/
theorem phi_inv : φ⁻¹ = φ - 1 := by
  have hphi_ne : φ ≠ 0 := phi_pos.ne'
  have h := phi_equation
  have h1 : φ^2 / φ = (φ + 1) / φ := by rw [h]
  have h2 : φ = 1 + φ⁻¹ := by
    field_simp at h1
    field_simp
    nlinarith [phi_pos]
  linarith

/-! ## Geometric scale sequences and additive closure -/

/-- A geometric scale sequence: levels `1, r, r ^ 2, ...` with `r > 0`, `r ≠ 1`. -/
structure GeometricScaleSequence where
  /-- The common ratio between consecutive levels. -/
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_ne_one : ratio ≠ 1

/-- The `n`-th level of the sequence. -/
noncomputable def GeometricScaleSequence.scale (S : GeometricScaleSequence) (n : ℕ) : ℝ :=
  S.ratio ^ n

/-- Every level is positive. -/
lemma GeometricScaleSequence.scale_pos (S : GeometricScaleSequence) (n : ℕ) :
    0 < S.scale n := by
  unfold GeometricScaleSequence.scale
  exact pow_pos S.ratio_pos n

/-- Additive closure: the first two levels add up to the third.
For a geometric sequence this is the condition `1 + r = r ^ 2`. -/
def GeometricScaleSequence.IsClosed (S : GeometricScaleSequence) : Prop :=
  S.scale 0 + S.scale 1 = S.scale 2

/-- Additive closure gives the golden equation `r ^ 2 = r + 1`. -/
theorem closure_forces_golden_equation (S : GeometricScaleSequence)
    (h_closed : S.IsClosed) : S.ratio ^ 2 = S.ratio + 1 := by
  unfold GeometricScaleSequence.IsClosed at h_closed
  unfold GeometricScaleSequence.scale at h_closed
  simp only [pow_zero, pow_one] at h_closed
  linarith

/-- Closure at any one level is the same condition as closure at level `0`:
for `r > 0`, `r ^ n + r ^ (n + 1) = r ^ (n + 2)` holds exactly when
`r ^ 2 = r + 1`. -/
theorem level_closure_iff {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r ^ n + r ^ (n + 1) = r ^ (n + 2) ↔ r ^ 2 = r + 1 := by
  have hn : (0 : ℝ) < r ^ n := pow_pos hr n
  constructor
  · intro h
    have h' : r ^ n * (r ^ 2 - (r + 1)) = 0 := by
      have e : r ^ n * (r ^ 2 - (r + 1)) = r ^ (n + 2) - (r ^ n + r ^ (n + 1)) := by ring
      rw [e, h, sub_self]
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hn.ne'
    · linarith
  · intro h
    have e : r ^ n + r ^ (n + 1) = r ^ n * (r + 1) := by ring
    have e2 : r ^ (n + 2) = r ^ n * r ^ 2 := by ring
    rw [e, e2, h]

/-! ## Self-similarity -/

/-- A self-similar structure with scale ratio `ratio`: a positive ratio other
than `1` whose geometric sequence is additively closed. -/
structure SelfSimilar where
  /-- The scale ratio. -/
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_ne_one : ratio ≠ 1
  /-- Scale invariance is witnessed by a closed geometric scale sequence. -/
  scale_invariant :
    ∃ S : GeometricScaleSequence, S.ratio = ratio ∧ S.IsClosed

/-- The golden constraint `r ^ 2 = r + 1`. -/
def satisfies_golden_constraint (r : ℝ) : Prop := r^2 = r + 1

/-- Closed geometric self-similarity gives the golden constraint. -/
theorem self_similar_forces_golden_constraint (S : SelfSimilar) :
    satisfies_golden_constraint S.ratio := by
  rcases S.scale_invariant with ⟨G, hratio, hclosed⟩
  unfold satisfies_golden_constraint
  rw [← hratio]
  exact closure_forces_golden_equation G hclosed

/-- `φ` satisfies the golden constraint. -/
theorem phi_satisfies : satisfies_golden_constraint φ := phi_equation

/-- The golden constraint has exactly one positive solution, and it is `φ`.
The equation `r ^ 2 = r + 1` has the two roots `(1 ± √5) / 2`; only the
larger one is positive. -/
theorem golden_constraint_unique {r : ℝ} (hr_pos : 0 < r) (hr_eq : satisfies_golden_constraint r) :
    r = φ := by
  simp only [satisfies_golden_constraint] at hr_eq
  have h : r^2 - r - 1 = 0 := by linarith
  have h5 : Real.sqrt 5 > 2 := by
    have h4 : (4 : ℝ) < 5 := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt 5 > Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) h4
      _ = 2 := hsqrt4
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hphi_satisfies : φ^2 = φ + 1 := phi_equation
  nlinarith [sq_nonneg (r - φ), sq_nonneg (r + φ - 1), phi_pos, hsq5]

/-- `φ` is the unique positive self-similar ratio. -/
theorem phi_unique_self_similar {r : ℝ} (hr_pos : 0 < r) (hr_eq : satisfies_golden_constraint r) :
    r = φ :=
  golden_constraint_unique hr_pos hr_eq

/-- The ratio of every self-similar structure is the golden ratio. -/
theorem self_similar_ratio_eq_phi (S : SelfSimilar) : S.ratio = φ :=
  golden_constraint_unique S.ratio_pos (self_similar_forces_golden_constraint S)

/-! ## The structure exists -/

/-- The geometric sequence with ratio `φ`. -/
noncomputable def goldenSequence : GeometricScaleSequence where
  ratio := φ
  ratio_pos := phi_pos
  ratio_ne_one := phi_ne_one

/-- The golden sequence is additively closed. -/
theorem goldenSequence_isClosed : goldenSequence.IsClosed := by
  show φ ^ 0 + φ ^ 1 = φ ^ 2
  rw [pow_zero, pow_one]
  linarith [phi_equation]

/-- The self-similar structure with ratio `φ`. -/
noncomputable def goldenSelfSimilar : SelfSimilar where
  ratio := φ
  ratio_pos := phi_pos
  ratio_ne_one := phi_ne_one
  scale_invariant := ⟨goldenSequence, rfl, goldenSequence_isClosed⟩

/-- Exactly one positive real satisfies `r ^ 2 = r + 1`. -/
theorem existsUnique_golden_ratio : ∃! r : ℝ, 0 < r ∧ r ^ 2 = r + 1 :=
  ⟨φ, ⟨phi_pos, phi_equation⟩, fun _ hr => golden_constraint_unique hr.1 hr.2⟩

/-- Summary: `φ` solves the golden equation, it is the only positive solution,
and a self-similar structure with that ratio exists. -/
theorem golden_ratio_forced :
    (φ^2 = φ + 1) ∧
    (∀ r : ℝ, r > 0 → r^2 = r + 1 → r = φ) ∧
    (∀ S : SelfSimilar, S.ratio = φ) ∧
    (∃ S : SelfSimilar, S.ratio = φ) :=
  ⟨phi_equation,
    fun _ hr heq => golden_constraint_unique hr heq,
    self_similar_ratio_eq_phi,
    ⟨goldenSelfSimilar, rfl⟩⟩

end GoldenRatio
end Forcing
end RecognitionPhysics
