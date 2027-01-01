import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.QuarticLogCounterexample

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

def reparamDiagonal (s : ℝ) : ℝ :=
  4 * s + 18 * s^2 + 16 * s^3 + 4 * s^4

def degreeTwoDiagonal (c s : ℝ) : ℝ :=
  4 * (s + s^2) + c * (s + s^2)^2

theorem reparam_diagonal_not_degree_two :
    ¬ ∃ c : ℝ, ∀ s : ℝ, reparamDiagonal s = degreeTwoDiagonal c s := by
  intro h
  rcases h with ⟨c, hc⟩
  have h1 := hc 1
  have h2 := hc 2
  unfold reparamDiagonal degreeTwoDiagonal at h1 h2
  norm_num at h1 h2

  linarith

theorem reparam_coefficients_obstruct_degree_two
    (c : ℝ) :
    ¬ (∀ s : ℝ, reparamDiagonal s = degreeTwoDiagonal c s) := by
  intro h
  exact reparam_diagonal_not_degree_two ⟨c, h⟩

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
