import RecognitionPhysics.Derivation.Constants.PlanckScaleMatching

namespace RecognitionPhysics.Derivation
namespace Constants
namespace ExtremumResidualStability

open PlanckScaleMatching

theorem extremum_residual_stability
    (ε : ℝ) (_hε : 0 ≤ ε)
    (lam : ℝ) (hlam : 0 < lam)
    (hnear : |J_curv lam - J_bit_val| ≤ ε) :
    ∀ μ : ℝ, 0 < μ → J_curv μ = J_bit_val →
      |lam - μ| ≤ ε / (2 * (lam + μ)) := by
  intro μ hμ hμeq

  have hμ_id := extremum_unique μ hμ hμeq
  have hstar : J_curv lambda_rec_from_Jbit = J_bit_val := extremum_condition
  have hnear' : |J_curv lam - J_curv lambda_rec_from_Jbit| ≤ ε := by
    simpa [hstar] using hnear
  have hlam_add : 0 < lam + lambda_rec_from_Jbit :=
    add_pos hlam lambda_rec_from_Jbit_pos
  have hden : 0 < 2 * (lam + lambda_rec_from_Jbit) := by
    linarith [hlam_add]
  have hdiff :
      |2 * lam ^ 2 - 2 * lambda_rec_from_Jbit ^ 2| ≤ ε := by
    simpa [J_curv] using hnear'
  set a : ℝ := lam
  set b : ℝ := lambda_rec_from_Jbit
  have hbpos : 0 < b := lambda_rec_from_Jbit_pos
  have hab_add : 0 < a + b := by
    dsimp [a, b]; exact hlam_add
  have hsum : 0 ≤ a + b := le_of_lt hab_add
  have hsq : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
    have hfactor : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    have hsum_abs : |a + b| = a + b := abs_of_nonneg hsum
    calc
      |a ^ 2 - b ^ 2| = |(a - b) * (a + b)| := by rw [hfactor]
      _ = |a - b| * |a + b| := abs_mul _ _
      _ = |a - b| * (a + b) := by rw [hsum_abs]
  have hfactor2 : |2 * a ^ 2 - 2 * b ^ 2| = 2 * |a - b| * (a + b) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hrew : 2 * a ^ 2 - 2 * b ^ 2 = 2 * (a ^ 2 - b ^ 2) := by ring
    calc
      |2 * a ^ 2 - 2 * b ^ 2| = |2 * (a ^ 2 - b ^ 2)| := by rw [hrew]
      _ = |2| * |a ^ 2 - b ^ 2| := abs_mul _ _
      _ = 2 * |a ^ 2 - b ^ 2| := by rw [abs_of_pos h2]
      _ = 2 * (|a - b| * (a + b)) := by rw [hsq]
      _ = 2 * |a - b| * (a + b) := by ring
  have hle : 2 * |a - b| * (a + b) ≤ ε := by
    have : |2 * a ^ 2 - 2 * b ^ 2| ≤ ε := by
      simpa [a, b] using hdiff
    rw [← hfactor2]
    exact this
  have hdist : |a - b| ≤ ε / (2 * (a + b)) := by
    have hden' : 0 < 2 * (a + b) := by
      dsimp [a, b]; exact hden
    have hmul : |a - b| * (2 * (a + b)) ≤ ε := by
      calc
        |a - b| * (2 * (a + b)) = 2 * |a - b| * (a + b) := by ring
        _ ≤ ε := hle
    exact (le_div_iff₀ hden').2 hmul

  simpa [a, b, hμ_id] using hdist

end ExtremumResidualStability
end Constants
end RecognitionPhysics.Derivation
