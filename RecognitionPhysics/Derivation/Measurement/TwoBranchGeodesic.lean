import Mathlib
import RecognitionPhysics.Derivation.Measurement.PathAction

/-!
# Two-branch paths

The angle restrictions and rate equations specify the model. The
normalization uses the complementary squared sine and cosine.
-/

namespace RecognitionPhysics.Derivation
namespace Measurement

open Real

structure TwoBranchRotation where
  θ_s : ℝ
  θ_s_bounds : 0 < θ_s ∧ θ_s < π/2
  T : ℝ
  T_pos : 0 < T

noncomputable def residualAction (rot : TwoBranchRotation) : ℝ :=
  π/2 - rot.θ_s

noncomputable def residualNorm (rot : TwoBranchRotation) : ℝ :=
  residualAction rot

noncomputable def rateAction (rot : TwoBranchRotation) : ℝ :=
  - Real.log (Real.sin rot.θ_s)

lemma rateAction_pos (rot : TwoBranchRotation) : 0 < rateAction rot := by
  unfold rateAction
  apply neg_pos.mpr
  have ⟨h1, h2⟩ := rot.θ_s_bounds
  have hsin_pos : 0 < Real.sin rot.θ_s :=
    sin_pos_of_pos_of_lt_pi h1 (by linarith : rot.θ_s < π)

  have hsin_lt_one : Real.sin rot.θ_s < 1 := by
    have hx1 : -(π / 2) ≤ rot.θ_s := by linarith
    have hlt : rot.θ_s < π / 2 := h2
    have : Real.sin rot.θ_s < Real.sin (π / 2) :=
      sin_lt_sin_of_lt_of_le_pi_div_two hx1 le_rfl hlt
    simpa [Real.sin_pi_div_two] using this
  exact Real.log_neg hsin_pos hsin_lt_one

theorem born_weight_from_rate (rot : TwoBranchRotation) :
  Real.exp (- 2 * rateAction rot) = (Real.sin rot.θ_s) ^ 2 := by
  unfold rateAction

  have ⟨h1, h2⟩ := rot.θ_s_bounds
  have hsin_pos : 0 < Real.sin rot.θ_s :=
    sin_pos_of_pos_of_lt_pi h1 (by linarith : rot.θ_s < π)
  calc Real.exp (- 2 * (- Real.log (Real.sin rot.θ_s)))
      = Real.exp (2 * Real.log (Real.sin rot.θ_s)) := by ring_nf
      _ = Real.exp (Real.log ((Real.sin rot.θ_s) ^ 2)) := by
        congr 1
        exact (Real.log_pow (Real.sin rot.θ_s) 2).symm
      _ = (Real.sin rot.θ_s) ^ 2 := Real.exp_log (pow_pos hsin_pos 2)

noncomputable def initialAmplitudeSquared (rot : TwoBranchRotation) : ℝ :=
  (Real.sin rot.θ_s) ^ 2

noncomputable def complementAmplitudeSquared (rot : TwoBranchRotation) : ℝ :=
  (Real.cos rot.θ_s) ^ 2

theorem amplitudes_normalized (rot : TwoBranchRotation) :
  initialAmplitudeSquared rot + complementAmplitudeSquared rot = 1 := by
  unfold initialAmplitudeSquared complementAmplitudeSquared
  exact Real.sin_sq_add_cos_sq rot.θ_s

theorem residual_action_invariant (rot : TwoBranchRotation) :
  residualAction rot = π/2 - rot.θ_s := rfl

end Measurement
end RecognitionPhysics.Derivation
