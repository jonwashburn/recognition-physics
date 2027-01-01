import RecognitionPhysics.Derivation.Cost.RawContactCurvatureControl

namespace RecognitionPhysics.Cost.RawContactTail

namespace RawDerivativeAlgebra

inductive Expr where
  | constant : ℝ → Expr
  | ratio : Expr
  | invRoot : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

noncomputable def evaluate : Expr → ℝ → ℝ
  | .constant c, _ => c
  | .ratio, s => s / Real.sqrt (s ^ 2 + 4)
  | .invRoot, s => 1 / Real.sqrt (s ^ 2 + 4)
  | .add a b, s => evaluate a s + evaluate b s
  | .mul a b, s => evaluate a s * evaluate b s

noncomputable def bound : Expr → ℝ
  | .constant c => |c|
  | .ratio => 1
  | .invRoot => 1
  | .add a b => bound a + bound b
  | .mul a b => bound a * bound b

theorem bound_nonneg (e : Expr) : 0 ≤ bound e := by
  induction e with
  | constant c => exact abs_nonneg c
  | ratio => exact zero_le_one
  | invRoot => exact zero_le_one
  | add a b ha hb => exact add_nonneg ha hb
  | mul a b ha hb => exact mul_nonneg ha hb

theorem ratio_abs_le (s : ℝ) : |evaluate .ratio s| ≤ 1 := by
  have hr : (2 : ℝ) ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hrpos : 0 < Real.sqrt (s ^ 2 + 4) := by linarith
  have hs : |s| ≤ Real.sqrt (s ^ 2 + 4) := by
    calc
      |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ Real.sqrt (s ^ 2 + 4) := Real.sqrt_le_sqrt (by linarith)
  dsimp [evaluate]
  rw [abs_div, abs_of_pos hrpos]
  exact (div_le_one hrpos).2 hs

theorem invRoot_abs_le (s : ℝ) : |evaluate .invRoot s| ≤ 1 := by
  have hr : (2 : ℝ) ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hrpos : 0 < Real.sqrt (s ^ 2 + 4) := by linarith
  dsimp [evaluate]
  rw [abs_div, abs_one, abs_of_pos hrpos]
  exact (div_le_one hrpos).2 (by linarith)

theorem abs_evaluate_le (e : Expr) (s : ℝ) : |evaluate e s| ≤ bound e := by
  induction e with
  | constant c => exact le_rfl
  | ratio => exact ratio_abs_le s
  | invRoot => exact invRoot_abs_le s
  | add a b ha hb => exact (abs_add_le _ _).trans (add_le_add ha hb)
  | mul a b ha hb =>
      change |evaluate a s * evaluate b s| ≤ bound a * bound b
      rw [abs_mul]
      exact mul_le_mul ha hb (abs_nonneg _) (bound_nonneg a)

def differentiate : Expr → Expr
  | .constant _ => .constant 0
  | .ratio => .mul (.constant 4) (.mul .invRoot (.mul .invRoot .invRoot))
  | .invRoot => .mul (.constant (-1)) (.mul .ratio (.mul .invRoot .invRoot))
  | .add a b => .add (differentiate a) (differentiate b)
  | .mul a b => .add (.mul (differentiate a) b) (.mul a (differentiate b))

theorem hasDerivAt_ratio (s : ℝ) :
    HasDerivAt (evaluate .ratio) (evaluate (differentiate .ratio) s) s := by
  have hrad : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * s) s := by
    convert ((hasDerivAt_id s).pow 2).add_const 4 using 1 <;> dsimp <;> ring
  have hpos : 0 < s ^ 2 + 4 := by nlinarith [sq_nonneg s]
  have hzpos : 0 < Real.sqrt (s ^ 2 + 4) := Real.sqrt_pos.2 hpos
  have hz : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4))
      (2 * s / (2 * Real.sqrt (s ^ 2 + 4))) s := by
    convert hrad.sqrt (ne_of_gt hpos) using 1 <;> simp
  have hd := (hasDerivAt_id s).div hz (ne_of_gt hzpos)
  have hsq := Real.sq_sqrt hpos.le
  convert hd using 1 <;> dsimp [evaluate, differentiate]
  field_simp [ne_of_gt hzpos]
  nlinarith [hsq]

theorem hasDerivAt_invRoot (s : ℝ) :
    HasDerivAt (evaluate .invRoot) (evaluate (differentiate .invRoot) s) s := by
  have hrad : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * s) s := by
    convert ((hasDerivAt_id s).pow 2).add_const 4 using 1 <;> dsimp <;> ring
  have hpos : 0 < s ^ 2 + 4 := by nlinarith [sq_nonneg s]
  have hzpos : 0 < Real.sqrt (s ^ 2 + 4) := Real.sqrt_pos.2 hpos
  have hz : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4))
      (2 * s / (2 * Real.sqrt (s ^ 2 + 4))) s := by
    convert hrad.sqrt (ne_of_gt hpos) using 1 <;> simp
  have hd := (hasDerivAt_const s (1 : ℝ)).div hz (ne_of_gt hzpos)
  convert hd using 1 <;> dsimp [evaluate, differentiate]
  field_simp [ne_of_gt hzpos]
  ring

theorem hasDerivAt_evaluate (e : Expr) (s : ℝ) :
    HasDerivAt (evaluate e) (evaluate (differentiate e) s) s := by
  induction e with
  | constant c => exact hasDerivAt_const s c
  | ratio => exact hasDerivAt_ratio s
  | invRoot => exact hasDerivAt_invRoot s
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

end RawDerivativeAlgebra

open RawDerivativeAlgebra

noncomputable def rawXSlopeExpr : Expr :=
  .mul (.constant (1 / 2)) (.add (.constant 1) .ratio)

theorem evaluate_rawXSlopeExpr (s : ℝ) : evaluate rawXSlopeExpr s = rawXSlope s := by
  dsimp [rawXSlopeExpr, evaluate, rawXSlope]
  ring

noncomputable def rawXSlopeDerivativeExpr : ℕ → Expr
  | 0 => rawXSlopeExpr
  | n + 1 => differentiate (rawXSlopeDerivativeExpr n)

noncomputable def rawFDerivative : ℕ → ℝ → ℝ
  | 0 => rawF
  | n + 1 => fun s =>
      (evaluate (rawXSlopeDerivativeExpr n) s +
        evaluate (rawXSlopeDerivativeExpr n) (s + 1)) / 2

theorem rawFDerivative_zero : rawFDerivative 0 = rawF := rfl

theorem rawFDerivative_one : rawFDerivative 1 = rawFSlope := by
  funext s
  simp only [rawFDerivative, rawXSlopeDerivativeExpr, evaluate_rawXSlopeExpr, rawFSlope]

theorem hasDerivAt_rawFDerivative (n : ℕ) (s : ℝ) :
    HasDerivAt (rawFDerivative n) (rawFDerivative (n + 1) s) s := by
  cases n with
  | zero =>
      change HasDerivAt rawF (rawFDerivative 1 s) s
      rw [rawFDerivative_one]
      exact hasDerivAt_rawF s
  | succ n =>
      have hshift : HasDerivAt
          (fun t : ℝ => evaluate (rawXSlopeDerivativeExpr n) (t + 1))
          (evaluate (differentiate (rawXSlopeDerivativeExpr n)) (s + 1)) s := by
        convert (hasDerivAt_evaluate (rawXSlopeDerivativeExpr n) (s + 1)).comp s
          ((hasDerivAt_id s).add_const 1) using 1 <;> simp
      exact ((hasDerivAt_evaluate (rawXSlopeDerivativeExpr n) s).add hshift).div_const 2

theorem rawFDerivative_two : rawFDerivative 2 = rawFCurvature := by
  funext s
  have h := hasDerivAt_rawFDerivative 1 s
  rw [rawFDerivative_one] at h
  exact h.unique (hasDerivAt_rawFSlope s)

theorem rawFDerivative_eq_iteratedDeriv (n : ℕ) :
    rawFDerivative n = iteratedDeriv n rawF := by
  induction n with
  | zero => exact iteratedDeriv_zero.symm
  | succ n ih =>
      rw [iteratedDeriv_succ, ← ih]
      funext s
      exact (hasDerivAt_rawFDerivative n s).deriv.symm

noncomputable def rawFDerivativeBound (n : ℕ) : ℝ :=
  bound (rawXSlopeDerivativeExpr n)

theorem rawFDerivativeBound_nonneg (n : ℕ) : 0 ≤ rawFDerivativeBound n :=
  bound_nonneg _

theorem rawFDerivative_succ_abs_le (n : ℕ) (s : ℝ) :
    |rawFDerivative (n + 1) s| ≤ rawFDerivativeBound n := by
  change |(evaluate (rawXSlopeDerivativeExpr n) s +
    evaluate (rawXSlopeDerivativeExpr n) (s + 1)) / 2| ≤
      bound (rawXSlopeDerivativeExpr n)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans (by
    linarith [abs_evaluate_le (rawXSlopeDerivativeExpr n) s,
      abs_evaluate_le (rawXSlopeDerivativeExpr n) (s + 1)])

theorem iteratedDeriv_rawF_succ_abs_le (n : ℕ) (s : ℝ) :
    |iteratedDeriv (n + 1) rawF s| ≤ rawFDerivativeBound n := by
  rw [← rawFDerivative_eq_iteratedDeriv]
  exact rawFDerivative_succ_abs_le n s

theorem continuous_rawFDerivative (n : ℕ) : Continuous (rawFDerivative n) :=
  continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_rawFDerivative n s).continuousAt)

theorem measurable_rawFDerivative (n : ℕ) : Measurable (rawFDerivative n) :=
  (continuous_rawFDerivative n).measurable

theorem rawFDerivative_lipschitz (n : ℕ) :
    LipschitzWith ⟨rawFDerivativeBound n, rawFDerivativeBound_nonneg n⟩
      (rawFDerivative n) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hasDerivAt_rawFDerivative n s).differentiableAt)
  intro s
  rw [(hasDerivAt_rawFDerivative n s).deriv]
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, Real.norm_eq_abs] using rawFDerivative_succ_abs_le n s

theorem rawFDerivative_sub_bound (n : ℕ) (s t : ℝ) :
    |rawFDerivative n s - rawFDerivative n t| ≤
      rawFDerivativeBound n * |s - t| := by
  simpa only [Real.dist_eq] using (rawFDerivative_lipschitz n).dist_le_mul s t

theorem rawFDerivative_taylor_remainder (n : ℕ) (s t : ℝ) :
    |rawFDerivative n (s + t) - rawFDerivative n s -
        rawFDerivative (n + 1) s * t| ≤
      rawFDerivativeBound (n + 1) * |t| ^ 2 := by
  let R : ℝ → ℝ := fun u => rawFDerivative n (s + u) - rawFDerivative n s -
    rawFDerivative (n + 1) s * u
  have hd (u : ℝ) : HasDerivAt R
      (rawFDerivative (n + 1) (s + u) - rawFDerivative (n + 1) s) u := by
    have ha := (hasDerivAt_rawFDerivative n (s + u)).comp u
      ((hasDerivAt_id u).const_add s)
    convert (ha.sub_const (rawFDerivative n s)).sub
      ((hasDerivAt_id u).const_mul (rawFDerivative (n + 1) s)) using 1 <;> simp [R]
  have hb (u : ℝ) (hu : u ∈ segment ℝ (0 : ℝ) t) :
      ‖rawFDerivative (n + 1) (s + u) - rawFDerivative (n + 1) s‖ ≤
        rawFDerivativeBound (n + 1) * |t| := by
    have hu' : |u| ≤ |t| := by
      simpa only [sub_zero, Real.norm_eq_abs] using norm_sub_le_of_mem_segment hu
    calc
      ‖rawFDerivative (n + 1) (s + u) - rawFDerivative (n + 1) s‖ =
          |rawFDerivative (n + 1) (s + u) - rawFDerivative (n + 1) s| :=
        Real.norm_eq_abs _
      _ ≤ rawFDerivativeBound (n + 1) * |s + u - s| :=
        rawFDerivative_sub_bound (n + 1) (s + u) s
      _ ≤ rawFDerivativeBound (n + 1) * |t| := by
        simpa only [add_sub_cancel_left] using
          mul_le_mul_of_nonneg_left hu' (rawFDerivativeBound_nonneg (n + 1))
  have h := (convex_segment (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hb
    (left_mem_segment ℝ (0 : ℝ) t) (right_mem_segment ℝ (0 : ℝ) t)
  simpa [R, Real.norm_eq_abs, pow_two, mul_assoc] using h

end RecognitionPhysics.Cost.RawContactTail
