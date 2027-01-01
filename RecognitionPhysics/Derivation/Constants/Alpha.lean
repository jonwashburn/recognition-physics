import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight

/-!
# An exponential model of the inverse coupling

The model defines the seed as 44π and the inverse coupling as the seed
times the exponential of the negative gap divided by that seed.
`alphaInv_components_eq` exhibits the two supplied quantities in that
definition. It gives no uniqueness or measurement result.
-/

namespace RecognitionPhysics.Derivation
namespace Constants

noncomputable section

@[simp] def alpha_seed : ℝ := 4 * Real.pi * 11

@[simp] def delta_kappa : ℝ := -(103 : ℝ) / (102 * Real.pi ^ 5)

@[simp] def alphaInv : ℝ := alpha_seed * Real.exp (-(f_gap / alpha_seed))

@[simp] def alpha : ℝ := 1 / alphaInv

lemma alphaInv_components_eq :
    (∃ (seed gap : ℝ),
      alphaInv = seed * Real.exp (-(gap / seed)) ∧
      seed = alpha_seed ∧
      gap = f_gap) := by
  refine ⟨alpha_seed, f_gap, ?_⟩
  simp

end

end Constants
end RecognitionPhysics.Derivation
