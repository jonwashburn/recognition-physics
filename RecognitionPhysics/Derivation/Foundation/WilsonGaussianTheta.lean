import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonGaussianTheta

open Complex Real
open scoped BigOperators
noncomputable section

def nativeGaussianThetaTerm (a x : ℝ) (n : ℤ) : ℂ :=
  cexp (-π * (a : ℂ) * (n : ℂ) ^ 2 +
    2 * π * I * (x : ℂ) * (n : ℂ))

def nativeGaussianDualTerm (a x : ℝ) (n : ℤ) : ℝ :=
  rexp (-π / a * ((n : ℝ) - x) ^ 2)

def nativeGaussianTheta (a x : ℝ) : ℂ :=
  ∑' n : ℤ, nativeGaussianThetaTerm a x n

def nativeGaussianDualSum (a x : ℝ) : ℝ :=
  ∑' n : ℤ, nativeGaussianDualTerm a x n

private lemma summable_nativeGaussianThetaTerm
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable (nativeGaussianThetaTerm a x) := by
  have hτ : 0 < (I * (a : ℂ)).im := by simpa using ha
  have h := (summable_jacobiTheta₂_term_iff (x : ℂ) (I * (a : ℂ))).2 hτ
  unfold nativeGaussianThetaTerm
  refine h.congr ?_
  intro n
  simp only [jacobiTheta₂_term]
  congr 1
  push_cast
  ring_nf <;> simp [I_sq] <;> ring

private lemma nativeGaussianDualTerm_exp_bound
    {a : ℝ} (ha : 0 < a) (x : ℝ) (n : ℤ) :
    -π / a * ((n : ℝ) - x) ^ 2 ≤
      -π * ((1 / a) * (n : ℝ) ^ 2 -
        2 * (|x| / a) * ((|n| : ℤ) : ℝ)) := by
  have hnx : (n : ℝ) * x ≤ ((|n| : ℤ) : ℝ) * |x| := by
    calc
      (n : ℝ) * x ≤ |(n : ℝ) * x| := le_abs_self _
      _ = |(n : ℝ)| * |x| := abs_mul _ _
      _ = ((|n| : ℤ) : ℝ) * |x| := by rw [Int.cast_abs]
  have hquad :
      (n : ℝ) ^ 2 - 2 * ((|n| : ℤ) : ℝ) * |x| ≤
        (n : ℝ) ^ 2 - 2 * (n : ℝ) * x + x ^ 2 := by
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  calc
    -π / a * ((n : ℝ) - x) ^ 2 =
        (-π / a) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x + x ^ 2) := by ring
    _ ≤ (-π / a) *
          ((n : ℝ) ^ 2 - 2 * ((|n| : ℤ) : ℝ) * |x|) := by
      exact mul_le_mul_of_nonpos_left hquad
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ha.le)
    _ = -π * ((1 / a) * (n : ℝ) ^ 2 -
          2 * (|x| / a) * ((|n| : ℤ) : ℝ)) := by
      ring

private lemma summable_nativeGaussianDualTerm
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable (nativeGaussianDualTerm a x) := by
  have hT : 0 < (1 / a : ℝ) := one_div_pos.mpr ha
  have hmajorant :=
    summable_pow_mul_jacobiTheta₂_term_bound (|x| / a) hT 0
  apply Summable.of_nonneg_of_le
    (fun n => by
      unfold nativeGaussianDualTerm
      exact (Real.exp_pos _).le)
    (fun n => by
      simp only [nativeGaussianDualTerm, pow_zero, one_mul]
      rw [Real.exp_le_exp]
      simpa only [Int.cast_abs] using nativeGaussianDualTerm_exp_bound ha x n)
    hmajorant

private lemma nativeGaussianDualTerm_ofReal_eq
    {a : ℝ} (ha : 0 < a) (x : ℝ) (n : ℤ) :
    (nativeGaussianDualTerm a x n : ℂ) =
      cexp (-π / (a : ℂ) *
        ((n : ℂ) + I * (I * (x : ℂ))) ^ 2) := by
  unfold nativeGaussianDualTerm
  rw [ofReal_exp]
  congr 1
  push_cast
  ring_nf <;> simp [I_sq] <;> ring

theorem summable_native_gaussian_theta
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable (nativeGaussianThetaTerm a x) :=
  summable_nativeGaussianThetaTerm ha x

theorem summable_native_gaussian_dual
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable (nativeGaussianDualTerm a x) :=
  summable_nativeGaussianDualTerm ha x

theorem native_gaussian_dual_sum_pos
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < nativeGaussianDualSum a x := by
  unfold nativeGaussianDualSum
  exact (summable_nativeGaussianDualTerm ha x).tsum_pos
    (fun n => by
      unfold nativeGaussianDualTerm
      exact (Real.exp_pos _).le)
    0 (by
      unfold nativeGaussianDualTerm
      exact Real.exp_pos _)

theorem native_gaussian_theta_poisson
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    nativeGaussianTheta a x =
      ((1 / a ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((nativeGaussianDualSum a x : ℝ) : ℂ) := by
  have hpoisson := Complex.tsum_exp_neg_quadratic
    (a := (a : ℂ)) (b := I * (x : ℂ)) (by simpa using ha)
  have hfactor :
      ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (a : ℂ) ^ (1 / 2 : ℂ) :=
    by simpa using (ofReal_cpow ha.le (1 / 2 : ℝ))
  unfold nativeGaussianTheta nativeGaussianDualSum
  rw [ofReal_tsum]
  calc
    (∑' n : ℤ, nativeGaussianThetaTerm a x n) =
        ∑' n : ℤ, cexp (-π * (a : ℂ) * (n : ℂ) ^ 2 +
          2 * π * (I * (x : ℂ)) * (n : ℂ)) := by
      apply tsum_congr
      intro n
      unfold nativeGaussianThetaTerm
      congr 1
      ring
    _ = 1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        (∑' n : ℤ, cexp (-π / (a : ℂ) *
          ((n : ℂ) + I * (I * (x : ℂ))) ^ 2)) := hpoisson
    _ = 1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        (∑' n : ℤ, (nativeGaussianDualTerm a x n : ℂ)) := by
      congr 1
      apply tsum_congr
      intro n
      exact (nativeGaussianDualTerm_ofReal_eq ha x n).symm
    _ = ((1 / a ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (∑' n : ℤ, (nativeGaussianDualTerm a x n : ℂ)) := by
      rw [← hfactor]
      simp only [ofReal_div, ofReal_one]

theorem native_gaussian_theta_real_pos
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < (nativeGaussianTheta a x).re := by
  have hroot : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
  have hdual := native_gaussian_dual_sum_pos ha x
  have h := congrArg Complex.re (native_gaussian_theta_poisson ha x)
  calc
    (nativeGaussianTheta a x).re =
        (1 / a ^ (1 / 2 : ℝ)) * nativeGaussianDualSum a x := by
      simpa [nativeGaussianTheta, nativeGaussianDualSum, Complex.mul_re] using h
    _ > 0 := mul_pos (one_div_pos.mpr hroot) hdual

theorem native_gaussian_theta_nonneg
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ (nativeGaussianTheta a x).re :=
  (native_gaussian_theta_real_pos ha x).le

theorem native_gaussian_theta_im_eq_zero
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (nativeGaussianTheta a x).im = 0 := by
  have h := congrArg Complex.im (native_gaussian_theta_poisson ha x)
  simpa [Complex.mul_im] using h

end
end RecognitionPhysics.Derivation.Foundation.WilsonGaussianTheta
