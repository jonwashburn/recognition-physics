import RecognitionPhysics.Derivation.Foundation.WilsonGaussianCompletion
import Mathlib.Analysis.Real.Pi.Bounds

namespace RecognitionPhysics.Derivation.Foundation.WilsonGaussianThetaBounds

open WilsonGaussianCompletion
open scoped BigOperators
noncomputable section

theorem integer_geometric_sum :
    HasSum (fun n : ℤ => (1 / 64 : ℝ) ^ n.natAbs) (65 / 63 : ℝ) := by
  have h := hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 64 : ℝ)| < 1)
  have h' := h.mul_left (1 / 64 : ℝ)
  have hh : HasSum (fun n : ℕ => (1 / 64 : ℝ) ^ (n + 1))
      ((1 / 64 : ℝ) * (1 - 1 / 64)⁻¹) := by
    simpa only [pow_succ, mul_comm] using h'
  have hnabs (n : ℕ) : (-(n + 1 : ℤ)).natAbs = n + 1 := by
    rw [Int.natAbs_neg]
    exact_mod_cast Int.natAbs_natCast (n + 1)
  have hz := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => (1 / 64 : ℝ) ^ n.natAbs)
    (by simpa only [Int.natAbs_natCast] using h) (by simpa only [hnabs] using hh)
  convert hz using 1 <;> norm_num

theorem gaussian_coefficient_geometric {t : ℝ} (ht : 12 ≤ t) (n : ℤ) :
    gaussianCoeff t n ≤ (1 / 64 : ℝ) ^ n.natAbs := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he6 : (64 : ℝ) ≤ Real.exp 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he1 6
    norm_num [← Real.exp_nat_mul] at h ⊢
    exact h
  have he : Real.exp (-6 : ℝ) ≤ (1 / 64 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr he6
  have hn : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
      exact_mod_cast (show n.natAbs ≤ n.natAbs ^ 2 by nlinarith [Nat.le_mul_self n.natAbs])
    simpa only [Nat.cast_natAbs, Int.cast_abs, sq_abs] using h
  calc
    gaussianCoeff t n ≤ Real.exp ((n.natAbs : ℝ) * (-6)) := by
      apply Real.exp_le_exp.mpr
      dsimp [gaussianCoeff]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (n : ℝ))]
    _ = Real.exp (-6 : ℝ) ^ n.natAbs := Real.exp_nat_mul _ _
    _ ≤ (1 / 64 : ℝ) ^ n.natAbs := pow_le_pow_left₀ (Real.exp_pos _).le he _

theorem large_precision_theta_le {t : ℝ} (ht : 12 ≤ t) :
    (∑' n : ℤ, gaussianCoeff t n) ≤ (65 / 63 : ℝ) := by
  have hs : Summable (fun n : ℤ => gaussianCoeff t n) := by
    simpa only [abs_of_nonneg (gaussianCoeff_nonneg _)] using
      summable_gaussianCoeff (show 0 < t by linarith)
  rw [← integer_geometric_sum.tsum_eq]
  exact hs.tsum_le_tsum (gaussian_coefficient_geometric ht) integer_geometric_sum.summable

theorem gaussian_theta_poisson_sqrt {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, gaussianCoeff t n) = Real.sqrt (2 * Real.pi / t) *
      ∑' n : ℤ, gaussianCoeff (4 * Real.pi ^ 2 / t) n := by
  have ha : 0 < t / (2 * Real.pi) := by positivity
  have hp := Real.tsum_exp_neg_mul_int_sq ha
  have hcoef : (1 : ℝ) / (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) =
      Real.sqrt (2 * Real.pi / t) := by
    rw [← Real.sqrt_eq_rpow]
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  rw [hcoef] at hp
  convert hp using 1
  · apply tsum_congr
    intro n
    unfold gaussianCoeff
    congr 1
    field_simp
    <;> ring
  · congr 1
    apply tsum_congr
    intro n
    unfold gaussianCoeff
    congr 1
    field_simp
    <;> ring

theorem theta_at_one_fiftieth_lt :
    (∑' n : ℤ, gaussianCoeff (1 / 50 : ℝ) n) < 19 := by
  rw [gaussian_theta_poisson_sqrt (by norm_num : (0 : ℝ) < 1 / 50)]
  have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hdual : (12 : ℝ) ≤ 4 * Real.pi ^ 2 / (1 / 50 : ℝ) := by nlinarith
  have hs : Real.sqrt (2 * Real.pi / (1 / 50 : ℝ)) < 18 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 18)]
    have h := Real.pi_lt_d4
    norm_num
    linarith
  calc
    _ ≤ Real.sqrt (2 * Real.pi / (1 / 50 : ℝ)) * (65 / 63 : ℝ) :=
      mul_le_mul_of_nonneg_left (large_precision_theta_le hdual) (Real.sqrt_nonneg _)
    _ < (18 : ℝ) * (65 / 63 : ℝ) := mul_lt_mul_of_pos_right hs (by norm_num)
    _ < 19 := by norm_num

end
end RecognitionPhysics.Derivation.Foundation.WilsonGaussianThetaBounds
