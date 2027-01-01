import RecognitionPhysics.Derivation.Cost.Derivative

namespace RecognitionPhysics.Derivation
namespace Cost

open Real

private lemma exp_taylor4_bound (L : ℝ) (hL : |L| ≤ 1) :
    |exp L - (1 + L + L ^ 2 / 2 + L ^ 3 / 6)| ≤
      (5 / 96 : ℝ) * |L| ^ 4 := by
  have h := Real.exp_bound (x := L) hL (n := 4) (by norm_num : 0 < (4 : ℕ))
  have hsum : (∑ m ∈ Finset.range 4, L ^ m / (m.factorial : ℝ)) =
      1 + L + L ^ 2 / 2 + L ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hcoef : (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) =
      5 / 96 := by
    norm_num [Nat.factorial]
  rw [hsum, hcoef] at h
  simpa [mul_comm] using h

private lemma exp_neg_taylor4_bound (L : ℝ) (hL : |L| ≤ 1) :
    |exp (-L) - (1 - L + L ^ 2 / 2 - L ^ 3 / 6)| ≤
      (5 / 96 : ℝ) * |L| ^ 4 := by
  have h := Real.exp_bound (x := -L) (by simpa [abs_neg] using hL)
      (n := 4) (by norm_num : 0 < (4 : ℕ))
  have hsum : (∑ m ∈ Finset.range 4, (-L) ^ m / (m.factorial : ℝ)) =
      1 - L + L ^ 2 / 2 - L ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hcoef : (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) =
      5 / 96 := by
    norm_num [Nat.factorial]
  rw [hsum, abs_neg, hcoef] at h
  simpa [mul_comm] using h

private lemma abs_div_two (z : ℝ) : |z / 2| = |z| / 2 := by
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem Jcost_exp_quadratic_error (L : ℝ) (hL : |L| ≤ 1) :
    |Jcost (exp L) - L ^ 2 / 2| ≤ (5 / 96 : ℝ) * |L| ^ 4 := by
  have hplus := exp_taylor4_bound L hL
  have hminus := exp_neg_taylor4_bound L hL
  have hsplit : Jcost (exp L) - L ^ 2 / 2 =
      (exp L - (1 + L + L ^ 2 / 2 + L ^ 3 / 6)) / 2 +
        (exp (-L) - (1 - L + L ^ 2 / 2 - L ^ 3 / 6)) / 2 := by
    rw [Jcost_exp]
    ring
  rw [hsplit]
  calc
    |(exp L - (1 + L + L ^ 2 / 2 + L ^ 3 / 6)) / 2 +
        (exp (-L) - (1 - L + L ^ 2 / 2 - L ^ 3 / 6)) / 2| ≤
        |(exp L - (1 + L + L ^ 2 / 2 + L ^ 3 / 6)) / 2| +
          |(exp (-L) - (1 - L + L ^ 2 / 2 - L ^ 3 / 6)) / 2| :=
      abs_add_le _ _
    _ = |exp L - (1 + L + L ^ 2 / 2 + L ^ 3 / 6)| / 2 +
          |exp (-L) - (1 - L + L ^ 2 / 2 - L ^ 3 / 6)| / 2 := by
      rw [abs_div_two, abs_div_two]
    _ ≤ ((5 / 96 : ℝ) * |L| ^ 4) / 2 +
          ((5 / 96 : ℝ) * |L| ^ 4) / 2 := by
      gcongr
    _ = (5 / 96 : ℝ) * |L| ^ 4 := by ring

theorem Jcost_exp_approx (L : ℝ) (hL : |L| ≤ 1) :
    |Jcost (exp L) - L ^ 2 / 2| ≤ |L| ^ 3 / 2 := by
  have h4 : |L| ^ 4 ≤ |L| ^ 3 := by
    exact pow_le_pow_of_le_one (abs_nonneg L) hL (by norm_num)
  have h3 : 0 ≤ |L| ^ 3 := pow_nonneg (abs_nonneg L) 3
  calc
    |Jcost (exp L) - L ^ 2 / 2| ≤ (5 / 96 : ℝ) * |L| ^ 4 :=
      Jcost_exp_quadratic_error L hL
    _ ≤ (5 / 96 : ℝ) * |L| ^ 3 :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ ≤ |L| ^ 3 / 2 := by nlinarith

theorem remJ_unit_quadratic_error (L : ℝ) (hL : |L| ≤ 1) :
    |remJ 1 L - L ^ 2 / 2| ≤ (5 / 96 : ℝ) * |L| ^ 4 := by
  rw [remJ_unit]
  exact Jcost_exp_quadratic_error L hL

theorem Jcost_exp_even (L : ℝ) : Jcost (exp (-L)) = Jcost (exp L) := by
  rw [Jcost_exp, Jcost_exp]
  simp only [neg_neg]
  ring

end Cost
end RecognitionPhysics.Derivation
