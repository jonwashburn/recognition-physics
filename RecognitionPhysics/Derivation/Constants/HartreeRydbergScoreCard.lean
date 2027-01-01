import Mathlib
import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.AlphaModelBounds

namespace RecognitionPhysics.Derivation.Constants.HartreeRydbergScoreCard

open RecognitionPhysics.Derivation.Constants

noncomputable section

noncomputable def row_hartree_over_rest : ℝ := alpha ^ 2

noncomputable def row_rydberg_over_rest : ℝ := alpha ^ 2 / 2

noncomputable def row_bohr_over_reduced_compton : ℝ := alphaInv

private theorem alphaInv_gt : (137.030 : ℝ) < alphaInv := by
  linarith [alphaInv_model_bounds.1]

private theorem alphaInv_lt : alphaInv < (137.039 : ℝ) := by
  linarith [alphaInv_model_bounds.2]

private theorem alphaInv_pos : 0 < alphaInv := by
  linarith [alphaInv_gt]

theorem row_hartree_over_rest_eq : row_hartree_over_rest = 1 / alphaInv ^ 2 := by
  unfold row_hartree_over_rest alpha
  field_simp [ne_of_gt alphaInv_pos]

theorem row_rydberg_over_rest_eq :
    row_rydberg_over_rest = 1 / (2 * alphaInv ^ 2) := by
  unfold row_rydberg_over_rest alpha
  field_simp [ne_of_gt alphaInv_pos]

theorem row_hartree_over_rest_lower :
    (5.32e-5 : ℝ) < row_hartree_over_rest := by
  rw [row_hartree_over_rest_eq]
  have hpos : 0 < alphaInv ^ 2 := sq_pos_of_ne_zero (ne_of_gt alphaInv_pos)
  rw [lt_div_iff₀ hpos]
  have hsq : alphaInv ^ 2 < (137.039 : ℝ) ^ 2 := by
    nlinarith [alphaInv_lt, alphaInv_gt]
  have hnum : (5.32e-5 : ℝ) * (137.039 : ℝ) ^ 2 < 1 := by norm_num
  nlinarith

theorem row_hartree_over_rest_upper :
    row_hartree_over_rest < (5.33e-5 : ℝ) := by
  rw [row_hartree_over_rest_eq]
  have hpos : 0 < alphaInv ^ 2 := sq_pos_of_ne_zero (ne_of_gt alphaInv_pos)
  rw [div_lt_iff₀ hpos]
  have hsq : (137.030 : ℝ) ^ 2 < alphaInv ^ 2 := by
    nlinarith [alphaInv_gt, alphaInv_lt]
  have hnum : 1 < (5.33e-5 : ℝ) * (137.030 : ℝ) ^ 2 := by norm_num
  nlinarith

theorem row_hartree_over_rest_bracket :
    (5.32e-5 : ℝ) < row_hartree_over_rest ∧
      row_hartree_over_rest < (5.33e-5 : ℝ) :=
  ⟨row_hartree_over_rest_lower, row_hartree_over_rest_upper⟩

theorem row_rydberg_over_rest_lower :
    (2.66e-5 : ℝ) < row_rydberg_over_rest := by
  rw [row_rydberg_over_rest_eq]
  have hsqpos : 0 < alphaInv ^ 2 := sq_pos_of_ne_zero (ne_of_gt alphaInv_pos)
  have hpos : 0 < 2 * alphaInv ^ 2 := by nlinarith
  rw [lt_div_iff₀ hpos]
  have hsq : alphaInv ^ 2 < (137.039 : ℝ) ^ 2 := by
    nlinarith [alphaInv_lt, alphaInv_gt]
  have hnum : (2.66e-5 : ℝ) * (2 * (137.039 : ℝ) ^ 2) < 1 := by norm_num
  nlinarith

theorem row_rydberg_over_rest_upper :
    row_rydberg_over_rest < (2.665e-5 : ℝ) := by
  rw [row_rydberg_over_rest_eq]
  have hsqpos : 0 < alphaInv ^ 2 := sq_pos_of_ne_zero (ne_of_gt alphaInv_pos)
  have hpos : 0 < 2 * alphaInv ^ 2 := by nlinarith
  rw [div_lt_iff₀ hpos]
  have hsq : (137.030 : ℝ) ^ 2 < alphaInv ^ 2 := by
    nlinarith [alphaInv_gt, alphaInv_lt]
  have hnum : 1 < (2.665e-5 : ℝ) * (2 * (137.030 : ℝ) ^ 2) := by norm_num
  nlinarith

theorem row_rydberg_over_rest_bracket :
    (2.66e-5 : ℝ) < row_rydberg_over_rest ∧
      row_rydberg_over_rest < (2.665e-5 : ℝ) :=
  ⟨row_rydberg_over_rest_lower, row_rydberg_over_rest_upper⟩

theorem row_bohr_over_reduced_compton_eq :
    row_bohr_over_reduced_compton = alphaInv := rfl

theorem row_bohr_over_reduced_compton_bracket :
    (137.030 : ℝ) < row_bohr_over_reduced_compton ∧
      row_bohr_over_reduced_compton < (137.039 : ℝ) :=
  ⟨alphaInv_gt, alphaInv_lt⟩

structure HartreeRydbergScoreCardCert where
  hartree_closed : row_hartree_over_rest = 1 / alphaInv ^ 2
  rydberg_closed : row_rydberg_over_rest = 1 / (2 * alphaInv ^ 2)
  bohr_closed : row_bohr_over_reduced_compton = alphaInv
  hartree_bracket :
    (5.32e-5 : ℝ) < row_hartree_over_rest ∧
      row_hartree_over_rest < (5.33e-5 : ℝ)
  rydberg_bracket :
    (2.66e-5 : ℝ) < row_rydberg_over_rest ∧
      row_rydberg_over_rest < (2.665e-5 : ℝ)
  bohr_bracket :
    (137.030 : ℝ) < row_bohr_over_reduced_compton ∧
      row_bohr_over_reduced_compton < (137.039 : ℝ)

theorem hartreeRydbergScoreCardCert_holds :
    Nonempty HartreeRydbergScoreCardCert :=
  ⟨{ hartree_closed := row_hartree_over_rest_eq
     rydberg_closed := row_rydberg_over_rest_eq
     bohr_closed := row_bohr_over_reduced_compton_eq
     hartree_bracket := row_hartree_over_rest_bracket
     rydberg_bracket := row_rydberg_over_rest_bracket
     bohr_bracket := row_bohr_over_reduced_compton_bracket }⟩

end

end RecognitionPhysics.Derivation.Constants.HartreeRydbergScoreCard
