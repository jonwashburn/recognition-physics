import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Cost.FunctionalEquation

/-!
# Defect of the addition equation

The identities concern the defect itself. The last estimate proves
positivity of a specified error expression. It gives no approximation
theorem for functions of small defect.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace Stability

open Real Cost.FunctionalEquation

def dAlembertDefect (H : ℝ → ℝ) (t u : ℝ) : ℝ :=
  H (t + u) + H (t - u) - 2 * H t * H u

lemma defect_zero_iff_dAlembert (H : ℝ → ℝ) (t u : ℝ) :
    dAlembertDefect H t u = 0 ↔ H (t + u) + H (t - u) = 2 * H t * H u := by
  simp [dAlembertDefect, sub_eq_zero]

lemma defect_even_in_t (H : ℝ → ℝ) (hEven : Function.Even H) (t u : ℝ) :
    dAlembertDefect H t u = dAlembertDefect H (-t) u := by
  simp only [dAlembertDefect]

  have h1 : H (t + u) = H (-t - u) := by
    calc H (t + u) = H (-(- (t + u))) := by ring_nf
      _ = H (-(-t - u)) := by ring_nf
      _ = H (-t - u) := hEven _
  have h2 : H (t - u) = H (-t + u) := by
    calc H (t - u) = H (-(-(t - u))) := by ring_nf
      _ = H (-(-t + u)) := by ring_nf
      _ = H (-t + u) := hEven _
  have h3 : H t = H (-t) := (hEven t).symm
  rw [h1, h2, h3]
  ring

lemma defect_even_in_u (H : ℝ → ℝ) (hEven : Function.Even H) (t u : ℝ) :
    dAlembertDefect H t u = dAlembertDefect H t (-u) := by
  simp only [dAlembertDefect]
  have h1 : H u = H (-u) := (hEven u).symm

  have heq1 : t - (-u) = t + u := by ring
  have heq2 : t + (-u) = t - u := by ring
  rw [heq1, heq2, ← h1]
  ring

lemma defect_symmetric (H : ℝ → ℝ) (hEven : Function.Even H) (t u : ℝ) :
    dAlembertDefect H t u = dAlembertDefect H u t := by
  simp only [dAlembertDefect]
  have h1 : t + u = u + t := add_comm t u
  have h2 : H (t - u) = H (u - t) := by
    calc H (t - u) = H (-(u - t)) := by ring_nf
      _ = H (u - t) := hEven _
  rw [h1, h2]
  ring

noncomputable def δ_error (ε B K h : ℝ) : ℝ :=
  ε / h^2 + (1 + B) * K * h / 3

lemma δ_error_pos (ε B K h : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) (hK : 0 ≤ K) (hh : 0 < h) :
    0 < δ_error ε B K h := by
  unfold δ_error
  have h1 : 0 < ε / h^2 := div_pos hε (pow_pos hh 2)
  have h2 : 0 ≤ (1 + B) * K * h / 3 := by positivity
  linarith

end Stability
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
