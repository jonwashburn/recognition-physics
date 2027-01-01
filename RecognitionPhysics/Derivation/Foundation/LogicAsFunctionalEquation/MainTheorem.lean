import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.PositiveRatioForcing
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.NoHiddenState
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.OperativeDomain

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

theorem no_hidden_state_logic_forces_rcl
    (C : ComparisonOperator)
    (hOp : OperativePositiveRatioComparison C)
    (hNoHidden : NoHiddenStateComposition C) :
    RCLFamily (derivedCost C) :=
  no_hidden_state_comparison_forces_rcl C hOp hNoHidden

theorem rcl_is_counted_once_logic_on_positive_ratios
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    RCLFamily (derivedCost C) :=
  finite_logical_comparison_forces_rcl C h

theorem operative_domain_rcl_logic_reality_chain
    (C : ComparisonOperator)
    (h : OperativeDomainStructure C) :
    SatisfiesLawsOfLogic C ∧ RCLFamily (derivedCost C) :=
  rcl_logic_reality_chain C h

theorem scale_free_counted_once_logic_forces_ratio_rcl
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    (∃ F : ℝ → ℝ, ∀ x y : ℝ, 0 < x → 0 < y → C x y = F (x / y)) ∧
    RCLFamily (derivedCost C) := by
  exact ⟨scale_free_comparison_factors_through_ratio C h.scale_invariant,
    finite_logical_comparison_forces_rcl C h⟩

theorem rcl_is_scale_free_counted_once_logic_on_positive_ratios
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    (∃ F : ℝ → ℝ, ∀ x y : ℝ, 0 < x → 0 < y → C x y = F (x / y)) ∧
    RCLFamily (derivedCost C) :=
  scale_free_counted_once_logic_forces_ratio_rcl C h

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
