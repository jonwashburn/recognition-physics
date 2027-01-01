import RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeArithmetic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeMoments

open MeasureTheory Real
set_option autoImplicit false

theorem inverse_power_exp_bound {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (t ^ n)⁻¹ * exp (-(1 / t)) ≤ (n.factorial : ℝ) := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  have h := Real.pow_div_factorial_le_exp (1 / t) (by positivity) n
  have h' : (1 / t) ^ n ≤ exp (1 / t) * (n.factorial : ℝ) :=
    (div_le_iff₀ hf).mp h
  have hm := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-(1 / t))).le
  have hc : exp (1 / t) * exp (-(1 / t)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    _ = (1 / t) ^ n * exp (-(1 / t)) := by simp [one_div, inv_pow]
    _ ≤ exp (1 / t) * (n.factorial : ℝ) * exp (-(1 / t)) := hm
    _ = (n.factorial : ℝ) := by nlinarith [hc]

theorem inverse_rpow_exp_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (s : ℝ) :
    t ^ (-s) * exp (-(1 / t)) ≤ ((Nat.ceil s).factorial : ℝ) := by
  have hp : t ^ (-s) ≤ t ^ (-(Nat.ceil s : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_le_neg (Nat.le_ceil s))
  calc
    _ ≤ t ^ (-(Nat.ceil s : ℝ)) * exp (-(1 / t)) := by gcongr
    _ = (t ^ Nat.ceil s)⁻¹ * exp (-(1 / t)) := by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast]
    _ ≤ _ := inverse_power_exp_bound ht _

theorem integrableOn_inverse_rpow_exp (s : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-s) * exp (-(1 / t))) (Set.Ioc 0 1) := by
  have hconst : IntegrableOn (fun _ : ℝ => ((Nat.ceil s).factorial : ℝ))
      (Set.Ioc 0 1) := integrableOn_const (by simp)
  apply hconst.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)]
  exact inverse_rpow_exp_bound ht.1 ht.2 s

theorem integrableOn_inverse_moment_of_envelope
    {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (hbound : ∀ t, 0 < t → t ≤ 1 → |f t| ≤ C * exp (-(1 / t))) (s : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-s) * f t) (Set.Ioc 0 1) := by
  apply ((integrableOn_inverse_rpow_exp s).const_mul C).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  calc
    _ ≤ t ^ (-s) * (C * exp (-(1 / t))) :=
      mul_le_mul_of_nonneg_left (hbound t ht.1 ht.2) (Real.rpow_nonneg ht.1.le _)
    _ = _ := by ring

end RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeMoments
