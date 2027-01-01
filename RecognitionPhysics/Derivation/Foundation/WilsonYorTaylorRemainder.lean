import RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonTaylorCancellation
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorTaylorRemainder

open MeasureTheory Real
open scoped BigOperators
noncomputable section

def expNegTaylor (y : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-y) ^ k / (Nat.factorial k : ℝ)

theorem abs_exp_neg_sub_expNegTaylor {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    |Real.exp (-y) - expNegTaylor y N| ≤ y ^ N / (Nat.factorial N : ℝ) := by
  by_cases hy0 : y = 0
  · subst y
    cases N with
    | zero => simp [expNegTaylor]
    | succ n =>
        have hsum : ∀ m : ℕ,
            (∑ k ∈ Finset.range (m + 1), (0 : ℝ) ^ k /
              (Nat.factorial k : ℝ)) = 1 := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [Finset.sum_range_succ]
              simp only [ihm, zero_div, add_zero, Nat.cast_ofNat, Nat.cast_one]
              simp
        simp [expNegTaylor, hsum n]
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    cases N with
    | zero =>
        rw [show expNegTaylor y 0 = 0 by simp [expNegTaylor], sub_zero,
          abs_of_pos (Real.exp_pos _)]
        simpa using (Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith))
    | succ n =>
        let f : ℝ → ℝ := fun z => Real.exp (-z)
        have hcont : ContDiffOn ℝ (n + 1) f (Set.Icc 0 y) := by
          fun_prop
        obtain ⟨ξ, hξ, hrem⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv
            (f := f) (x := y) (x₀ := 0) (n := n) hypos hcont
        have hderiv (k : ℕ) :
            iteratedDerivWithin k f (Set.Icc 0 y) 0 = (-1 : ℝ) ^ k := by
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hypos)]
          · simpa [f] using congrFun (iteratedDeriv_exp_const_mul k (-1)) 0
          · fun_prop
          · simp [hypos.le]
        have htaylor :
            taylorWithinEval f n (Set.Icc 0 y) 0 y = expNegTaylor y (n + 1) := by
          rw [taylor_within_apply]
          simp_rw [hderiv]
          simp only [sub_zero, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [div_eq_mul_inv]
          rw [neg_pow]
          ring
        have hderiv_rem :
            iteratedDeriv (n + 1) f ξ =
              (-1 : ℝ) ^ (n + 1) * Real.exp (-ξ) := by
          simpa [f] using congrFun (iteratedDeriv_exp_const_mul (n + 1) (-1)) ξ
        have hrem' :
            Real.exp (-y) - expNegTaylor y (n + 1) =
              iteratedDeriv (n + 1) f ξ * y ^ (n + 1) /
                (Nat.factorial (n + 1) : ℝ) := by
          calc
            Real.exp (-y) - expNegTaylor y (n + 1) =
                f y - taylorWithinEval f n (Set.Icc 0 y) 0 y := by
                  rw [htaylor]
            _ = iteratedDeriv (n + 1) f ξ * (y - 0) ^ (n + 1) /
                  (Nat.factorial (n + 1) : ℝ) := hrem
            _ = iteratedDeriv (n + 1) f ξ * y ^ (n + 1) /
                  (Nat.factorial (n + 1) : ℝ) := by rw [sub_zero]
        have hξnonneg : 0 ≤ ξ := le_of_lt hξ.1
        have hexp : |Real.exp (-ξ)| ≤ 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_one_iff.mpr
          linarith
        have hone : |(-1 : ℝ) ^ (n + 1)| = 1 := by simp
        have hfac : 0 ≤ (Nat.factorial (n + 1) : ℝ) := Nat.cast_nonneg _
        have hpow : |y ^ (n + 1)| = y ^ (n + 1) :=
          abs_of_nonneg (pow_nonneg hy (n + 1))
        rw [hrem']
        calc
          |iteratedDeriv (n + 1) f ξ * y ^ (n + 1) /
              (Nat.factorial (n + 1) : ℝ)| =
              |iteratedDeriv (n + 1) f ξ| * |y ^ (n + 1)| /
                (Nat.factorial (n + 1) : ℝ) := by
                  rw [abs_div, abs_of_nonneg hfac, abs_mul]
          _ = |Real.exp (-ξ)| * y ^ (n + 1) /
                (Nat.factorial (n + 1) : ℝ) := by
                  rw [hderiv_rem, abs_mul, hone, one_mul, hpow]
          _ ≤ 1 * y ^ (n + 1) /
                (Nat.factorial (n + 1) : ℝ) := by
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hexp (pow_nonneg hy (n + 1))) hfac
          _ = y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorTaylorRemainder
