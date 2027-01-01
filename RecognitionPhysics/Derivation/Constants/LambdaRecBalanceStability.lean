import Mathlib
import RecognitionPhysics.Derivation.Constants.LambdaRecDerivation

namespace RecognitionPhysics.Derivation.Constants.LambdaRecBalanceStability

open RecognitionPhysics.Derivation.Constants.LambdaRecDerivation

noncomputable section

def balanceResidualStabilityConst : ℝ := Real.sqrt 2

theorem balanceResidualStabilityConst_pos :
    0 < balanceResidualStabilityConst :=
  Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)

private theorem residual_at_lambda0_of_parent :
    balanceResidual lambda_0 = 0 :=
  (balance_unique_positive_root lambda_0 lambda_0_pos).mpr rfl

private theorem lambda0_sq_of_parent : lambda_0 ^ 2 = 1 / 2 := by
  have h := residual_at_lambda0_of_parent
  unfold balanceResidual J_curv J_bit_normalized at h
  linarith

private theorem abs_two_mul_sq_sub_one (x : ℝ) :
    |(2 : ℝ) * x ^ 2 - 1| = 2 * |x ^ 2 - 1 / 2| := by
  have : (2 : ℝ) * x ^ 2 - 1 = 2 * (x ^ 2 - 1 / 2) := by ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem half_over_lambda0 (eps : ℝ) :
    (eps / 2) / lambda_0 = eps / Real.sqrt 2 := by
  unfold lambda_0
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp
  rw [hsq2]

private theorem dist_to_pin_le (x eps : ℝ) (hx : 0 < x) (_heps : 0 ≤ eps)
    (hxε : |balanceResidual x| ≤ eps) :
    |x - lambda_0| ≤ eps / Real.sqrt 2 := by
  have hsq := lambda0_sq_of_parent
  have hxres : |2 * x ^ 2 - 1| ≤ eps := by
    simpa [balanceResidual, J_curv, J_bit_normalized] using hxε
  have hsq_diff : |x ^ 2 - (1 / 2 : ℝ)| ≤ eps / 2 := by
    have hmul : 2 * |x ^ 2 - 1 / 2| ≤ eps := by
      simpa [abs_two_mul_sq_sub_one x] using hxres
    have h2 : (0 : ℝ) < 2 := by norm_num
    exact (le_div_iff₀ h2).mpr (by linarith [hmul])
  have hdiff : |x ^ 2 - lambda_0 ^ 2| ≤ eps / 2 := by
    simpa [hsq] using hsq_diff
  have hsum_pos : 0 < x + lambda_0 := add_pos hx lambda_0_pos
  have hprod :
      |x - lambda_0| * (x + lambda_0) = |x ^ 2 - lambda_0 ^ 2| := by
    have habs : |x + lambda_0| = x + lambda_0 := abs_of_pos hsum_pos
    calc
      |x - lambda_0| * (x + lambda_0)
          = |x - lambda_0| * |x + lambda_0| := by rw [habs]
      _ = |(x - lambda_0) * (x + lambda_0)| := (abs_mul _ _).symm
      _ = |x ^ 2 - lambda_0 ^ 2| := by
        congr 1
        ring
  have hlam_pos : 0 < lambda_0 := lambda_0_pos
  have hbound : |x - lambda_0| ≤ (eps / 2) / lambda_0 := by
    have hden : lambda_0 ≤ x + lambda_0 := by linarith [le_of_lt hx]
    have hmul : |x - lambda_0| * (x + lambda_0) ≤ eps / 2 := by
      simpa [hprod] using hdiff
    have hmul' :
        |x - lambda_0| * lambda_0 ≤ |x - lambda_0| * (x + lambda_0) :=
      mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    have hmul'' : |x - lambda_0| * lambda_0 ≤ eps / 2 :=
      le_trans hmul' hmul
    exact (le_div_iff₀ hlam_pos).mpr hmul''
  rw [← half_over_lambda0 eps]
  exact hbound

theorem balance_residual_eps_stability
    (x y eps : ℝ) (hx : 0 < x) (hy : 0 < y) (heps : 0 ≤ eps)
    (hxε : |balanceResidual x| ≤ eps)
    (hyε : |balanceResidual y| ≤ eps) :
    |x - y| ≤ balanceResidualStabilityConst * eps := by
  have hxpin := dist_to_pin_le x eps hx heps hxε
  have hypin := dist_to_pin_le y eps hy heps hyε
  have htri : |x - y| ≤ |x - lambda_0| + |y - lambda_0| := by
    calc
      |x - y| = |x - lambda_0 + (lambda_0 - y)| := by ring_nf
      _ ≤ |x - lambda_0| + |lambda_0 - y| := abs_add_le _ _
      _ = |x - lambda_0| + |y - lambda_0| := by rw [abs_sub_comm lambda_0 y]
  have hsum :
      |x - lambda_0| + |y - lambda_0| ≤
        eps / Real.sqrt 2 + eps / Real.sqrt 2 :=
    add_le_add hxpin hypin
  have hrew :
      eps / Real.sqrt 2 + eps / Real.sqrt 2 =
        balanceResidualStabilityConst * eps := by
    unfold balanceResidualStabilityConst
    have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
    rw [hsq2]
    ring
  calc
    |x - y| ≤ |x - lambda_0| + |y - lambda_0| := htri
    _ ≤ eps / Real.sqrt 2 + eps / Real.sqrt 2 := hsum
    _ = balanceResidualStabilityConst * eps := hrew

end

end RecognitionPhysics.Derivation.Constants.LambdaRecBalanceStability
