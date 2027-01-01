import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.LinearLogicBridge

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

structure NoHiddenStateComposition (C : ComparisonOperator) where
  expr : CountedOnceResourceExpr
  symmetric_expr : ∀ u v, CountedOnceResourceExpr.eval expr u v =
    CountedOnceResourceExpr.eval expr v u
  composition : ∀ x y : ℝ, 0 < x → 0 < y →
    derivedCost C (x * y) + derivedCost C (x / y) =
      CountedOnceResourceExpr.eval expr (derivedCost C x) (derivedCost C y)

theorem no_hidden_state_implies_counted_once
    (C : ComparisonOperator)
    (h : NoHiddenStateComposition C) :
    CountedOnceComposition C := by
  refine ⟨fun u v => CountedOnceResourceExpr.eval h.expr u v, ?_, ?_, ?_⟩
  · exact CountedOnceResourceExpr.expr_induces_counted_once_combiner h.expr
  · exact h.symmetric_expr
  · exact h.composition

theorem no_hidden_state_comparison_forces_rcl
    (C : ComparisonOperator)
    (hOp : OperativePositiveRatioComparison C)
    (h : NoHiddenStateComposition C) :
    RCLFamily (derivedCost C) :=
  counted_once_combiner_forces_rcl C hOp
    (no_hidden_state_implies_counted_once C h)

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
