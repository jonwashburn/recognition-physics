import Mathlib
import RecognitionPhysics.Derivation.Constants.BalanceApproxMinimizerStability
import RecognitionPhysics.Derivation.Constants.LambdaRecDerivation

namespace RecognitionPhysics.Derivation.Constants.BalanceApproxMinimizerTwoBudgetSum

open RecognitionPhysics.Derivation.Constants.BalanceApproxMinimizerStability
open RecognitionPhysics.Derivation.Constants.LambdaRecDerivation

noncomputable section

private theorem abs_two_mul_sq_sub_one (t : ℝ) :
    |(2 : ℝ) * t ^ 2 - 1| = 2 * |t ^ 2 - 1 / 2| := by
  have : (2 : ℝ) * t ^ 2 - 1 = 2 * (t ^ 2 - 1 / 2) := by ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem inv_of_forced_root {lam : ℝ} (hpos : 0 < lam)
    (hres : balanceResidual lam = 0) :
    1 / lam = Real.sqrt 2 := by
  have hsq : lam ^ 2 = 1 / 2 := by
    have h := hres
    unfold balanceResidual J_curv J_bit_normalized at h
    linarith
  have hlam_eq : lam = 1 / Real.sqrt 2 := by
    have hsqrt : lam = Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (le_of_lt hpos), hsq]
    rw [hsqrt, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  rw [hlam_eq]
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [h2.ne']

private theorem dist_to_forced_root
    (x eps lam : ℝ) (hx : 0 < x) (_heps : 0 ≤ eps)
    (hlam_pos : 0 < lam) (hlam_res : balanceResidual lam = 0)
    (hxε : |balanceResidual x| ≤ eps) :
    |x - lam| ≤ eps / Real.sqrt 2 := by
  have hsq : lam ^ 2 = 1 / 2 := by
    have h := hlam_res
    unfold balanceResidual J_curv J_bit_normalized at h
    linarith
  have hxres : |2 * x ^ 2 - 1| ≤ eps := by
    simpa [balanceResidual, J_curv, J_bit_normalized] using hxε
  have hsq_diff : |x ^ 2 - (1 / 2 : ℝ)| ≤ eps / 2 := by
    have hmul : 2 * |x ^ 2 - 1 / 2| ≤ eps := by
      simpa [abs_two_mul_sq_sub_one x] using hxres
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hmul])
  have hdiff : |x ^ 2 - lam ^ 2| ≤ eps / 2 := by
    simpa [hsq] using hsq_diff
  have hsum_pos : 0 < x + lam := add_pos hx hlam_pos
  have hprod :
      |x - lam| * (x + lam) = |x ^ 2 - lam ^ 2| := by
    have habs : |x + lam| = x + lam := abs_of_pos hsum_pos
    calc
      |x - lam| * (x + lam)
          = |x - lam| * |x + lam| := by rw [habs]
      _ = |(x - lam) * (x + lam)| := (abs_mul _ _).symm
      _ = |x ^ 2 - lam ^ 2| := by
        congr 1
        ring
  have hbound : |x - lam| ≤ (eps / 2) / lam := by
    have hden : lam ≤ x + lam := by linarith [le_of_lt hx]
    have hmul : |x - lam| * (x + lam) ≤ eps / 2 := by
      simpa [hprod] using hdiff
    have hmul' :
        |x - lam| * lam ≤ |x - lam| * (x + lam) :=
      mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    have hmul'' : |x - lam| * lam ≤ eps / 2 :=
      le_trans hmul' hmul
    exact (le_div_iff₀ hlam_pos).mpr hmul''
  have hrew : (eps / 2) / lam = eps / Real.sqrt 2 := by
    have hinv := inv_of_forced_root hlam_pos hlam_res
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc
      (eps / 2) / lam = (eps / 2) * (1 / lam) := by field_simp
      _ = (eps / 2) * Real.sqrt 2 := by rw [hinv]
      _ = eps * (Real.sqrt 2 / 2) := by ring
      _ = eps / Real.sqrt 2 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        field_simp [h2.ne']
        rw [hsq2]
  rw [← hrew]
  exact hbound

private theorem residual_of_approx_min
    (x eps : ℝ) (_hx : 0 < x) (_heps : 0 ≤ eps)
    (hx_min : ∀ z : ℝ, 0 < z → |balanceResidual x| ≤ |balanceResidual z| + eps) :
    |balanceResidual x| ≤ eps := by
  obtain ⟨lam, ⟨hlam_pos, hlam_res⟩, _⟩ := lambda0_forced_in_cost_units
  have h := hx_min lam hlam_pos
  have hz : |balanceResidual lam| = 0 := by simp [hlam_res]
  linarith [h, hz]

theorem balance_approx_minimizers_two_budget_sum
    (epsx epsy : ℝ) (hx0 : 0 ≤ epsx) (hy0 : 0 ≤ epsy)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hx_min : ∀ z : ℝ, 0 < z → |balanceResidual x| ≤ |balanceResidual z| + epsx)
    (hy_min : ∀ z : ℝ, 0 < z → |balanceResidual y| ≤ |balanceResidual z| + epsy) :
    |x - y| ≤ (approxMinimizerStabilityConst / 2) * (epsx + epsy) := by
  by_cases hEq : epsx = epsy
  ·
    have hy' : ∀ z : ℝ, 0 < z → |balanceResidual y| ≤ |balanceResidual z| + epsx := by
      intro z hz; simpa [hEq] using hy_min z hz
    have hP :=
      balance_approx_minimizers_eps_close epsx hx0 x y hx hy hx_min hy'
    have hrew :
        (approxMinimizerStabilityConst / 2) * (epsx + epsy) =
          approxMinimizerStabilityConst * epsx := by
      rw [hEq]; ring
    exact hP.trans_eq hrew.symm
  ·
    obtain ⟨lam, ⟨hlam_pos, hlam_res⟩, _⟩ := lambda0_forced_in_cost_units
    have hxε := residual_of_approx_min x epsx hx hx0 hx_min
    have hyε := residual_of_approx_min y epsy hy hy0 hy_min
    have hx_pin := dist_to_forced_root x epsx lam hx hx0 hlam_pos hlam_res hxε
    have hy_pin := dist_to_forced_root y epsy lam hy hy0 hlam_pos hlam_res hyε
    have htri : |x - y| ≤ |x - lam| + |y - lam| := by
      calc
        |x - y| = |x - lam + (lam - y)| := by ring_nf
        _ ≤ |x - lam| + |lam - y| := abs_add_le _ _
        _ = |x - lam| + |y - lam| := by rw [abs_sub_comm lam y]
    have hhalf : (1 : ℝ) / Real.sqrt 2 = approxMinimizerStabilityConst / 2 := by
      unfold approxMinimizerStabilityConst
      have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [h2.ne']
      rw [hsq2]
    have hx' : |x - lam| ≤ (approxMinimizerStabilityConst / 2) * epsx := by
      have : |x - lam| ≤ epsx / Real.sqrt 2 := hx_pin
      have hrew : epsx / Real.sqrt 2 = (approxMinimizerStabilityConst / 2) * epsx := by
        rw [← hhalf]; ring
      exact this.trans_eq hrew
    have hy' : |y - lam| ≤ (approxMinimizerStabilityConst / 2) * epsy := by
      have : |y - lam| ≤ epsy / Real.sqrt 2 := hy_pin
      have hrew : epsy / Real.sqrt 2 = (approxMinimizerStabilityConst / 2) * epsy := by
        rw [← hhalf]; ring
      exact this.trans_eq hrew
    have hsum := add_le_add hx' hy'
    have hmul :
        (approxMinimizerStabilityConst / 2) * epsx +
            (approxMinimizerStabilityConst / 2) * epsy =
          (approxMinimizerStabilityConst / 2) * (epsx + epsy) := by ring
    exact le_trans htri (hsum.trans_eq hmul)

end

end RecognitionPhysics.Derivation.Constants.BalanceApproxMinimizerTwoBudgetSum
