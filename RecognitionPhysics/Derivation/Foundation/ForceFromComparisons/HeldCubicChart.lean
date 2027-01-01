import Mathlib
import RecognitionPhysics.Derivation.Cost

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable section

theorem held_J_expansion (ε : ℝ) (hε : -1 < ε) :
    RecognitionPhysics.Derivation.Cost.Jcost (1 + ε) = ε ^ 2 / 2 - ε ^ 3 / 2 + ε ^ 4 / (2 * (1 + ε)) := by
  have h : (1 + ε) ≠ 0 := (by linarith : (0 : ℝ) < 1 + ε).ne'
  unfold RecognitionPhysics.Derivation.Cost.Jcost
  field_simp
  ring

theorem held_J_sq_expansion (ε : ℝ) (hε : -1 < ε) :
    RecognitionPhysics.Derivation.Cost.Jcost ((1 + ε) ^ 2) =
      2 * ε ^ 2 - 2 * ε ^ 3 + ε ^ 4 * (5 + 4 * ε) / (2 * (1 + ε) ^ 2) := by
  have h : (1 + ε) ≠ 0 := (by linarith : (0 : ℝ) < 1 + ε).ne'
  unfold RecognitionPhysics.Derivation.Cost.Jcost
  field_simp
  ring

theorem library_shape_expansion (ε : ℝ) (hε : -1 < ε) :
    (1 + ε) ^ 2 * RecognitionPhysics.Derivation.Cost.Jcost ((1 + ε) ^ 2) = 2 * ε ^ 2 + 2 * ε ^ 3 + ε ^ 4 / 2 := by
  have h : (1 + ε) ≠ 0 := (by linarith : (0 : ℝ) < 1 + ε).ne'
  unfold RecognitionPhysics.Derivation.Cost.Jcost
  field_simp
  ring

theorem held_J_inverse_chart (s : ℝ) (hs : s < 1) :
    RecognitionPhysics.Derivation.Cost.Jcost (1 / (1 - s)) = s ^ 2 / 2 + s ^ 3 / 2 + s ^ 4 / (2 * (1 - s)) := by
  have h : (1 - s) ≠ 0 := (by linarith : (0 : ℝ) < 1 - s).ne'
  unfold RecognitionPhysics.Derivation.Cost.Jcost
  field_simp
  ring

theorem held_J_log_chart (t : ℝ) : RecognitionPhysics.Derivation.Cost.Jcost (Real.exp t) = Real.cosh t - 1 := by
  unfold RecognitionPhysics.Derivation.Cost.Jcost
  rw [Real.cosh_eq, Real.exp_neg]

theorem held_J_log_chart_even (t : ℝ) :
    RecognitionPhysics.Derivation.Cost.Jcost (Real.exp (-t)) = RecognitionPhysics.Derivation.Cost.Jcost (Real.exp t) := by
  rw [held_J_log_chart, held_J_log_chart, Real.cosh_neg]

theorem held_J_remainder_small (ε : ℝ) (h1 : -(1 / 2 : ℝ) ≤ ε) :
    |ε ^ 4 / (2 * (1 + ε))| ≤ ε ^ 4 := by
  have hd : (1 : ℝ) ≤ 2 * (1 + ε) := by linarith
  have hpos : (0 : ℝ) < 2 * (1 + ε) := by linarith
  have hn : (0 : ℝ) ≤ ε ^ 4 := by positivity
  rw [abs_of_nonneg (div_nonneg hn hpos.le), div_le_iff₀ hpos]
  nlinarith

theorem held_J_sq_remainder_small (ε : ℝ) (h1 : -(1 / 2 : ℝ) ≤ ε) (h2 : ε ≤ 1 / 2) :
    |ε ^ 4 * (5 + 4 * ε) / (2 * (1 + ε) ^ 2)| ≤ 14 * ε ^ 4 := by
  have hq : (1 / 2 : ℝ) ≤ 2 * (1 + ε) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < 2 * (1 + ε) ^ 2 := by linarith
  have hn : (0 : ℝ) ≤ ε ^ 4 := by positivity
  have h5 : (0 : ℝ) ≤ 5 + 4 * ε := by linarith
  have h7 : 5 + 4 * ε ≤ (7 : ℝ) := by linarith
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hn h5) hpos.le), div_le_iff₀ hpos]
  have : ε ^ 4 * (5 + 4 * ε) ≤ ε ^ 4 * 7 := mul_le_mul_of_nonneg_left h7 hn
  nlinarith

def kappaThree (c2 c3 : ℝ) : ℝ := (c3 / c2) / ((2 : ℝ) / 2)

theorem J_held_kappa : kappaThree (1 / 2) (-1 / 2) = -1 := by
  norm_num [kappaThree]

theorem J_sq_held_kappa : kappaThree 2 (-2) = -1 := by
  norm_num [kappaThree]

theorem J_log_chart_kappa : kappaThree (1 / 2) 0 = 0 := by
  norm_num [kappaThree]

theorem J_inverse_chart_kappa : kappaThree (1 / 2) (1 / 2) = 1 := by
  norm_num [kappaThree]

theorem library_kappa : kappaThree 2 2 = 1 := by
  norm_num [kappaThree]

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
