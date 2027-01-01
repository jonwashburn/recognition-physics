import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation.Constants.AlphaPrecision

open Constants

noncomputable section

noncomputable def alpha_seed : ℝ := 44 * Real.pi

theorem alpha_seed_eq : alpha_seed = 4 * Real.pi * 11 := by
  unfold alpha_seed; ring

theorem alpha_seed_positive : 0 < alpha_seed := by
  unfold alpha_seed; exact mul_pos (by norm_num) Real.pi_pos

theorem alpha_seed_gt_132 : (132 : ℝ) < alpha_seed := by
  unfold alpha_seed
  nlinarith [Real.pi_gt_three]

theorem alpha_seed_lt_176 : alpha_seed < (176 : ℝ) := by
  unfold alpha_seed
  nlinarith [Real.pi_lt_four]

noncomputable def curvature_correction : ℝ := phi ^ (-(5 : ℤ))

theorem curvature_correction_positive : 0 < curvature_correction := by
  unfold curvature_correction; exact zpow_pos phi_pos _

noncomputable def gap_correction (w : ℝ) (seed : ℝ) : ℝ :=
  seed * Real.exp (-(w * Real.log phi) / seed)

theorem gap_correction_positive (w seed : ℝ) (hw : 0 < w) (hs : 0 < seed) :
    0 < gap_correction w seed := by
  unfold gap_correction
  exact mul_pos hs (Real.exp_pos _)

structure AlphaPrecisionCert where

  seed_eq_four_pi_times_eleven : alpha_seed = 4 * Real.pi * 11
  seed_positive : 0 < alpha_seed
  curvature_positive : 0 < curvature_correction
  gap_positive : ∀ w seed, 0 < w → 0 < seed → 0 < gap_correction w seed

theorem alpha_precision_cert_exists : Nonempty AlphaPrecisionCert :=
  ⟨{ seed_eq_four_pi_times_eleven := alpha_seed_eq
     seed_positive := alpha_seed_positive
     curvature_positive := curvature_correction_positive
     gap_positive := gap_correction_positive }⟩

end

end RecognitionPhysics.Derivation.Constants.AlphaPrecision
