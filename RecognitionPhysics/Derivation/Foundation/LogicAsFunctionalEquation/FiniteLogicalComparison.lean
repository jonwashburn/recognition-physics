import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.CountOnceComparison
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.RealityStructure

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

open RecognitionPhysics.Derivation.Foundation.DAlembert.Inevitability

structure FiniteLogicalComparison (C : ComparisonOperator) : Prop where
  identity : Identity C
  non_contradiction : NonContradiction C
  totality : ExcludedMiddle C
  scale_invariant : ScaleInvariant C
  nontrivial : NonTrivial C
  counted_once_algebra : CountedOnceComposition C

theorem finite_logical_to_truth_evaluable
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    TruthEvaluableComparison C where
  self_evaluable := h.identity
  reorder_single_valued := h.non_contradiction
  determinate_continuous := h.totality
  composite_determinate := counted_once_to_finite_pairwise_polynomial C h.counted_once_algebra
  scale_free := h.scale_invariant
  nontrivial := h.nontrivial

theorem finite_logical_to_operative
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    OperativePositiveRatioComparison C where
  identity := h.identity
  non_contradiction := h.non_contradiction
  continuous := h.totality
  scale_invariant := h.scale_invariant
  non_trivial := h.nontrivial

theorem finite_logical_has_finite_closure
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    FinitePairwisePolynomialClosure C :=
  counted_once_to_finite_pairwise_polynomial C h.counted_once_algebra

theorem finite_logical_has_counted_once
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    CountedOnceComposition C :=
  h.counted_once_algebra

theorem finite_logical_satisfies_laws
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    SatisfiesLawsOfLogic C :=
  operative_to_laws_of_logic C
    (finite_logical_to_operative C h)
    (finite_logical_has_finite_closure C h)

theorem finite_logical_comparison_forces_rcl
    (C : ComparisonOperator)
    (h : FiniteLogicalComparison C) :
    RCLFamily (derivedCost C) :=
  counted_once_combiner_forces_rcl C
    (finite_logical_to_operative C h)
    (finite_logical_has_counted_once C h)

theorem continuous_composition_not_enough :
    ¬ ∃ c : ℝ, ∀ a b : ℝ, 0 < a → 0 < b →
      quarticCombiner a b = 2 * a + 2 * b + c * a * b :=
  quarticCombiner_not_rcl_family

theorem analytic_composition_not_enough :
    ¬ ∃ c : ℝ, ∀ s : ℝ, reparamDiagonal s = degreeTwoDiagonal c s :=
  reparam_diagonal_not_degree_two

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
