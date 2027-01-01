import RecognitionPhysics.Derivation.Cost.RawContactSlopeControl
import Mathlib.Analysis.Convex.Deriv

/-!
# Convexity of the contact series

The derivative estimates and interval in the statements control the
conclusion for this particular series.
-/

noncomputable section
namespace RecognitionPhysics.Cost.RawContactTail

set_option autoImplicit false

theorem rawFCurvature_pos (x : ℝ) : 0 < rawFCurvature x := by
  have hp (y : ℝ) : 0 < rawXCurvature y := by
    have hs : 0 < Real.sqrt (y ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    unfold rawXCurvature
    positivity
  exact div_pos (add_pos (hp x) (hp (x + 1))) (by norm_num)

theorem rawFSlope_strictMono : StrictMono rawFSlope :=
  strictMono_of_hasDerivAt_pos hasDerivAt_rawFSlope rawFCurvature_pos

theorem rawF_strictConvex : StrictConvexOn ℝ Set.univ rawF := by
  have hd : deriv rawF = rawFSlope := funext fun x => (hasDerivAt_rawF x).deriv
  apply StrictMono.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_rawF x).continuousAt)
  rw [hd]
  exact rawFSlope_strictMono

theorem rawF_symmetric_difference_pos (x d : ℝ) (hd : d ≠ 0) :
    0 < rawF (x + d) + rawF (x - d) - 2 * rawF x := by
  have hn : x + d ≠ x - d := by intro h; apply hd; linarith
  have h : rawF ((1 / 2 : ℝ) • (x + d) + (1 / 2 : ℝ) • (x - d)) <
      (1 / 2 : ℝ) • rawF (x + d) + (1 / 2 : ℝ) • rawF (x - d) :=
    rawF_strictConvex.2 (Set.mem_univ (x + d))
    (Set.mem_univ (x - d)) hn
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (x + d) + (1 / 2 : ℝ) * (x - d) = x by ring] at h
  linarith

theorem rawF_symmetric_difference_nonneg (x d : ℝ) :
    0 ≤ rawF (x + d) + rawF (x - d) - 2 * rawF x := by
  by_cases hd : d = 0
  · simp only [hd, add_zero, sub_zero]
    linarith
  · exact (rawF_symmetric_difference_pos x d hd).le

end RecognitionPhysics.Cost.RawContactTail
