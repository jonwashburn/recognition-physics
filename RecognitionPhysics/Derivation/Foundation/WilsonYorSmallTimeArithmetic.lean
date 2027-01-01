import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeArithmetic

open Real
set_option autoImplicit false

theorem factorial_weight_bound (β C : ℝ) (hβ : 0 ≤ β) (N : ℕ) :
    β ^ N / (N.factorial : ℝ) ≤
      exp (β * exp C - C * (N : ℝ)) := by
  have h := Real.pow_div_factorial_le_exp (β * exp C)
    (show 0 ≤ β * exp C by positivity) N
  rw [mul_pow, ← Real.exp_nat_mul] at h
  have hprod : β ^ N / (N.factorial : ℝ) * exp (C * (N : ℝ)) ≤
      exp (β * exp C) := by
    convert h using 1 <;> ring
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hprod

theorem ceiling_gaussian_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t / 2 ≤ 1 / (2 * t) + 4 := by
  have hu : (Nat.ceil (1 / t) : ℝ) ≤ 1 / t + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ 1 / t by positivity)).le
  have hs : ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 ≤ (1 / t + 2) ^ 2 := by
    nlinarith [sq_nonneg ((1 / t + 2) - ((Nat.ceil (1 / t) : ℝ) + 1)),
      (show 0 ≤ (Nat.ceil (1 / t) : ℝ) by positivity)]
  have heq : (1 / t + 2) ^ 2 * t / 2 = 1 / (2 * t) + 2 + 2 * t := by
    field_simp
    ring
  calc
    _ ≤ (1 / t + 2) ^ 2 * t / 2 := by gcongr
    _ = 1 / (2 * t) + 2 + 2 * t := heq
    _ ≤ _ := by linarith

theorem ceiling_exponent_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.pi ^ 2 / (2 * t) + ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t / 2 -
      ((Real.pi ^ 2 + 3) / 2) * (Nat.ceil (1 / t) : ℝ) ≤ 4 - 1 / t := by
  have hl : 1 / t ≤ (Nat.ceil (1 / t) : ℝ) := Nat.le_ceil _
  have hC : 0 ≤ (Real.pi ^ 2 + 3) / 2 := by positivity
  have hw := mul_le_mul_of_nonneg_left hl hC
  have hq := ceiling_gaussian_bound ht ht1
  have heq : Real.pi ^ 2 / (2 * t) + 1 / (2 * t) -
      ((Real.pi ^ 2 + 3) / 2) * (1 / t) = -(1 / t) := by ring
  linarith

theorem optimized_factorial_gaussian_bound {β t : ℝ}
    (hβ : 0 ≤ β) (ht : 0 < t) (ht1 : t ≤ 1) :
    β ^ Nat.ceil (1 / t) / ((Nat.ceil (1 / t)).factorial : ℝ) *
      exp (Real.pi ^ 2 / (2 * t) +
        ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t / 2) ≤
      exp (β * exp ((Real.pi ^ 2 + 3) / 2) + 4) * exp (-(1 / t)) := by
  have hf := factorial_weight_bound β ((Real.pi ^ 2 + 3) / 2) hβ
    (Nat.ceil (1 / t))
  calc
    _ ≤ exp (β * exp ((Real.pi ^ 2 + 3) / 2) -
          ((Real.pi ^ 2 + 3) / 2) * (Nat.ceil (1 / t) : ℝ)) *
        exp (Real.pi ^ 2 / (2 * t) +
          ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t / 2) := by gcongr
    _ ≤ exp (β * exp ((Real.pi ^ 2 + 3) / 2) + 4) * exp (-(1 / t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := ceiling_exponent_bound ht ht1
      linarith

end RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeArithmetic
