import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCCalibrationTarget
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCMinimalField

/-!
# Curvature and field membership

The conclusions concern the curvature at zero and membership of
specified constants in the field. A physical interpretation of the
integers in these statements requires additional arguments.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace ChainBridge

theorem jcost_log_eq_clog_one (t : ℝ) :
    Cost.Jcost (Real.exp t) = Real.cosh (1 * t) - 1 := by
  simp only [Cost.Jcost, one_mul, Real.cosh_eq, Real.exp_neg]

theorem jcost_logCurvature_one :
    deriv (deriv (fun t => Cost.Jcost (Real.exp t))) 0 = 1 := by
  have hfun : (fun t => Cost.Jcost (Real.exp t))
      = (fun t => Real.cosh (1 * t) - 1) := by
    funext t; exact jcost_log_eq_clog_one t
  rw [hfun, Calibration.logCurvature 1]
  norm_num

theorem phi_in_minimal_field : Real.goldenRatio ∈ MinimalField.rsField :=
  MinimalField.rsField_mem_phi

theorem delta_cost_feeds_rs_chain :
    deriv (deriv (fun t => Cost.Jcost (Real.exp t))) 0 = 1
      ∧ Real.goldenRatio ∈ MinimalField.rsField
      ∧ (MinimalField.rsField : Set ℝ).Countable :=
  ⟨jcost_logCurvature_one, phi_in_minimal_field, MinimalField.rsField_countable⟩

theorem rs_chain_all_rungs_in_field :
    deriv (deriv (fun t => Cost.Jcost (Real.exp t))) 0 = 1
      ∧ Real.goldenRatio ∈ MinimalField.rsField
      ∧ (8 : ℝ) ∈ MinimalField.rsField
      ∧ (3 : ℝ) ∈ MinimalField.rsField
      ∧ (MinimalField.rsField : Set ℝ).Countable :=
  ⟨jcost_logCurvature_one, phi_in_minimal_field,
    MinimalField.rsField_eight_tick, MinimalField.rsField_dimension,
    MinimalField.rsField_countable⟩

end ChainBridge
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
