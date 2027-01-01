import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Cost.FunctionalEquation

/-!
# A conditional classification

The smoothness and differential equation implications appear as
explicit premises. Normalization and the curvature at zero also
enter the identification with the hyperbolic cosine.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace Proof

open Real Cost.FunctionalEquation

def IsDAlembertSolution (H : ℝ → ℝ) : Prop :=
  H 0 = 1 ∧ ∀ t u, H (t + u) + H (t - u) = 2 * H t * H u

theorem dAlembert_solution_even (H : ℝ → ℝ) (h : IsDAlembertSolution H) :
    Function.Even H := by
  have h0 := h.1
  have heq := h.2
  intro u
  have := heq 0 u
  simp only [zero_add, zero_sub, h0, two_mul] at this
  linarith

theorem dAlembert_solution_deriv_zero (H : ℝ → ℝ) (h : IsDAlembertSolution H)
    (hDiff : DifferentiableAt ℝ H 0) :
    deriv H 0 = 0 := by
  have hEven := dAlembert_solution_even H h
  exact even_deriv_at_zero H hEven hDiff

theorem dAlembert_classification (H : ℝ → ℝ)
    (h : IsDAlembertSolution H)
    (hCont : Continuous H)
    (hCalib : deriv (deriv H) 0 = 1)

    (hSmooth : (H 0 = 1 → Continuous H → (∀ t u, H (t+u) + H (t-u) = 2 * H t * H u) → ContDiff ℝ ⊤ H))
    (hODE : (H 0 = 1 → Continuous H → (∀ t u, H (t+u) + H (t-u) = 2 * H t * H u) → deriv (deriv H) 0 = 1 → ∀ t, deriv (deriv H) t = H t))
    (hODECont : ((∀ t, deriv (deriv H) t = H t) → Continuous H))
    (hODEDiff : ((∀ t, deriv (deriv H) t = H t) → Continuous H → Differentiable ℝ H))
    (hBoot : ((∀ t, deriv (deriv H) t = H t) → Continuous H → Differentiable ℝ H → ContDiff ℝ 2 H)) :
    ∀ t, H t = cosh t :=
  dAlembert_cosh_solution H h.1 hCont h.2 hCalib hSmooth hODE hODECont hODEDiff hBoot

end Proof
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
