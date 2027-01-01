import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.AlphaDerivation

namespace RecognitionPhysics.Derivation.Constants.StrongCoupling

open Constants
open Constants.AlphaDerivation

noncomputable section

noncomputable def alpha_s_prediction : ℝ := phi ^ (-(3 : ℤ)) / Real.pi

theorem alpha_s_positive : 0 < alpha_s_prediction := by
  unfold alpha_s_prediction
  exact div_pos (zpow_pos phi_pos _) Real.pi_pos

noncomputable def gauge_sum_prediction : ℝ :=
  (cube_edges 3 : ℝ) * Real.pi

theorem gauge_sum_value : gauge_sum_prediction = 12 * Real.pi := by
  unfold gauge_sum_prediction cube_edges
  simp [D]

theorem gauge_sum_bounds :
    (36 : ℝ) < gauge_sum_prediction ∧ gauge_sum_prediction < (48 : ℝ) := by
  rw [gauge_sum_value]
  constructor <;> nlinarith [Real.pi_gt_three, Real.pi_lt_four]

structure StrongCouplingCert where
  positive : 0 < alpha_s_prediction
  gauge_structure : gauge_sum_prediction = 12 * Real.pi
  gauge_bounded : (36 : ℝ) < gauge_sum_prediction ∧ gauge_sum_prediction < 48

theorem strong_coupling_cert_exists : Nonempty StrongCouplingCert :=
  ⟨{ positive := alpha_s_positive
     gauge_structure := gauge_sum_value
     gauge_bounded := gauge_sum_bounds }⟩

end

end RecognitionPhysics.Derivation.Constants.StrongCoupling
