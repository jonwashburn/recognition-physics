import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants
namespace BoltzmannConstant

open Real

noncomputable def k_R : ℝ := Real.log Constants.phi

theorem k_R_pos : k_R > 0 := by
  unfold k_R
  apply Real.log_pos
  exact Constants.one_lt_phi

theorem k_R_ne_zero : k_R ≠ 0 := by
  exact ne_of_gt k_R_pos

theorem k_R_lt_half : k_R < (0.5 : ℝ) := by
  unfold k_R
  have h1 : Constants.phi < (1.62 : ℝ) := Constants.phi_lt_onePointSixTwo

  have h2 : Real.log Constants.phi < Real.log (1.62 : ℝ) := by
    apply Real.log_lt_log
    all_goals nlinarith [Constants.phi_pos]

  have h3 : Real.log (1.62 : ℝ) < (0.5 : ℝ) := by
    have h_exp : Real.exp (0.5 : ℝ) > (1.62 : ℝ) := by

      have h1 : |(0.5 : ℝ)| ≤ 1 := by norm_num [abs_of_nonneg]
      have h2 := Real.exp_bound h1 (by norm_num : (0 : ℕ) < 4)
      norm_num [Finset.sum_range_succ, Nat.factorial, abs] at h2 ⊢
      nlinarith [Real.exp_pos 0.5]
    have h_ln : Real.log (1.62 : ℝ) < (0.5 : ℝ) := by
      have h1 : Real.log (Real.exp (0.5 : ℝ)) = (0.5 : ℝ) := Real.log_exp (0.5 : ℝ)
      have h2 : Real.log (1.62 : ℝ) < Real.log (Real.exp (0.5 : ℝ)) := by
        apply Real.log_lt_log
        all_goals nlinarith [h_exp, Real.exp_pos 0.5]
      linarith [h1]
    linarith
  linarith

theorem k_R_bounds : (0.47 : ℝ) < k_R ∧ k_R < (0.49 : ℝ) := by
  unfold k_R
  have h1 : (1.61 : ℝ) < Constants.phi := Constants.phi_gt_onePointSixOne
  have h2 : Constants.phi < (1.62 : ℝ) := Constants.phi_lt_onePointSixTwo
  constructor
  ·
    have h_log_mono : Real.log (1.61 : ℝ) < Real.log Constants.phi := by
      apply Real.log_lt_log
      all_goals nlinarith [Constants.phi_pos]

    have h_lower : (0.47 : ℝ) < Real.log (1.61 : ℝ) := by
      have h_exp : Real.exp (0.47 : ℝ) < (1.61 : ℝ) := by

        have h1 : (0.47 : ℝ) ≥ 0 := by norm_num
        have h2 : (0.47 : ℝ) ≤ 1 := by norm_num
        have h3 := Real.exp_bound' h1 h2 (by norm_num : (0 : ℕ) < 4)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h3 ⊢
        nlinarith [Real.exp_pos 0.47]
      have h_ln : (0.47 : ℝ) < Real.log (1.61 : ℝ) := by
        have h1 : Real.log (Real.exp (0.47 : ℝ)) = (0.47 : ℝ) := Real.log_exp (0.47 : ℝ)
        have h2 : Real.log (Real.exp (0.47 : ℝ)) < Real.log (1.61 : ℝ) := by
          apply Real.log_lt_log
          all_goals nlinarith [h_exp, Real.exp_pos 0.47]
        linarith [h1]
      linarith
    linarith
  ·
    have h_log_mono : Real.log Constants.phi < Real.log (1.62 : ℝ) := by
      apply Real.log_lt_log
      all_goals nlinarith [Constants.phi_pos]

    have h_upper : Real.log (1.62 : ℝ) < (0.49 : ℝ) := by
      have h_exp : Real.exp (0.49 : ℝ) > (1.62 : ℝ) := by

        have h1 : |(0.49 : ℝ)| ≤ 1 := by norm_num [abs_of_nonneg]
        have h2 := Real.exp_bound h1 (by norm_num : (0 : ℕ) < 4)
        norm_num [Finset.sum_range_succ, Nat.factorial, abs] at h2 ⊢
        nlinarith [Real.exp_pos 0.49]
      have h_ln : Real.log (1.62 : ℝ) < (0.49 : ℝ) := by
        have h1 : Real.log (Real.exp (0.49 : ℝ)) = (0.49 : ℝ) := Real.log_exp (0.49 : ℝ)
        have h2 : Real.log (1.62 : ℝ) < Real.log (Real.exp (0.49 : ℝ)) := by
          apply Real.log_lt_log
          all_goals nlinarith [h_exp, Real.exp_pos 0.49]
        linarith [h1]
      linarith
    linarith

theorem k_R_eq_J_bit : k_R = Constants.J_bit := rfl

theorem thermal_energy_at_unit_T (T : ℝ) (hT : T = 1) : k_R * T = Real.log Constants.phi := by
  rw [hT]
  unfold k_R
  ring

end BoltzmannConstant
end Constants
end RecognitionPhysics.Derivation
