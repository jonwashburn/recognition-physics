import RecognitionPhysics.Derivation.Constants.BoltzmannConstant
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.KappaStabilityNoGo

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace KappaGamma

noncomputable section

def gaussianCycleFreeEnergy (κ : ℝ) : ℝ :=
  Real.log 48 - (5 / 2) * Real.log (2 * Real.pi) + (5 / 2) * Real.log κ

theorem gaussianCycleFreeEnergy_eq (κ : ℝ) :
    gaussianCycleFreeEnergy κ =
      (1 / 2) * Real.log 2304 - (5 / 2) * Real.log (2 * Real.pi) +
        (5 / 2) * Real.log κ := by
  have h : Real.log 2304 = 2 * Real.log 48 := by
    rw [show (2304 : ℝ) = 48 ^ 2 by norm_num, Real.log_pow]
    norm_num
  unfold gaussianCycleFreeEnergy
  linarith [h]

theorem gaussianCycleFreeEnergy_zero_iff {κ : ℝ} (_hκ : 0 < κ) :
    gaussianCycleFreeEnergy κ = 0 ↔
      Real.log κ = Real.log (2 * Real.pi) - (2 / 5) * Real.log 48 := by
  unfold gaussianCycleFreeEnergy
  constructor <;> intro h <;> linarith

theorem lnZ_zero_kappa_value {κ : ℝ} (hκ : 0 < κ)
    (h : gaussianCycleFreeEnergy κ = 0) :
    κ = Real.exp (Real.log (2 * Real.pi) - (2 / 5) * Real.log 48) := by
  rw [← Real.exp_log hκ, (gaussianCycleFreeEnergy_zero_iff hκ).mp h]

theorem alphaInv_gt_120 : (120 : ℝ) < Constants.alphaInv := by
  have hs : (0 : ℝ) < alpha_seed := AlphaExponentialForm.alpha_seed_positive
  have hp : (132 : ℝ) < alpha_seed := by
    unfold alpha_seed
    linarith [Real.pi_gt_d6]
  have hw : w8_from_eight_tick < 11 := by
    have ht : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hq : (0 : ℝ) < 204 + 130 * Real.sqrt 2 := by positivity
    unfold w8_from_eight_tick
    linarith [mul_lt_mul_of_pos_left Constants.phi_gt_onePointFive hq]
  have hg : f_gap < 6 := by
    have hl : Real.log phi < (0.5 : ℝ) := BoltzmannConstant.k_R_lt_half
    unfold f_gap
    linarith [mul_lt_mul_of_pos_left hl Constants.w8_pos]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(f_gap / alpha_seed))) hs.le
  have he : alpha_seed * (-(f_gap / alpha_seed) + 1) = alpha_seed - f_gap := by
    field_simp
    <;> ring
  rw [he] at h
  change 120 < alpha_seed * Real.exp (-(f_gap / alpha_seed))
  linarith

theorem lnZ_knife_edge_misses_band {κ : ℝ} (hκ : 0 < κ)
    (h : gaussianCycleFreeEnergy κ = 0) :
    alphaInvK κ > 137.039 := by
  have hκval : κ = Real.exp (Real.log (2 * Real.pi) - (2 / 5) * Real.log 48) :=
    lnZ_zero_kappa_value hκ h
  have hκ5 : κ ^ 5 = (2 * Real.pi) ^ 5 / 2304 := by
    rw [hκval, ← Real.exp_nat_mul]
    have he1 : (↑(5 : ℕ) : ℝ) *
          (Real.log (2 * Real.pi) - (2 / 5) * Real.log 48) =
        ↑(5 : ℕ) * Real.log (2 * Real.pi) - ↑(2 : ℕ) * Real.log 48 := by
      push_cast
      ring
    rw [he1, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity : (0 : ℝ) < 2 * Real.pi),
      Real.exp_log (by norm_num : (0 : ℝ) < 48)]
    norm_num
  have hκgt : (1.33 : ℝ) < κ := by
    have h2pi : (6.283184 : ℝ) < 2 * Real.pi := by
      have := Real.pi_gt_d6
      linarith
    have h5le : (6.283184 : ℝ) ^ 5 ≤ (2 * Real.pi) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt h2pi) 5
    have hnum : (2304 : ℝ) * (1.33 : ℝ) ^ 5 < (6.283184 : ℝ) ^ 5 := by
      norm_num
    have h5gt : (1.33 : ℝ) ^ 5 < κ ^ 5 := by
      rw [hκ5, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2304)]
      exact lt_of_lt_of_le (by rw [mul_comm]; exact hnum) h5le
    by_contra hle
    push_neg at hle
    have : κ ^ 5 ≤ (1.33 : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hκ) hle 5
    linarith
  have hα : (120 : ℝ) < Constants.alphaInv := alphaInv_gt_120
  have hmul : (1.33 : ℝ) * 120 < κ * Constants.alphaInv :=
    mul_lt_mul hκgt (le_of_lt hα) (by norm_num) (le_of_lt hκ)
  have hval : (1.33 : ℝ) * 120 = 159.6 := by norm_num
  show κ * Constants.alphaInv > 137.039
  linarith [hmul]

end

end KappaGamma
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
