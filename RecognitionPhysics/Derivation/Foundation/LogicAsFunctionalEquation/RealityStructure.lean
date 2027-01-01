import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.Canonicality

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

structure TruthEvaluableComparison (C : ComparisonOperator) : Prop where
  self_evaluable : ∀ x : ℝ, 0 < x → C x x = 0
  reorder_single_valued : ∀ x y : ℝ, 0 < x → 0 < y → C x y = C y x
  determinate_continuous :
    ContinuousOn (Function.uncurry C) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
  composite_determinate : FinitePairwisePolynomialClosure C
  scale_free : ScaleInvariant C
  nontrivial : NonTrivial C

theorem truth_eval_implies_identity
    (C : ComparisonOperator)
    (hT : TruthEvaluableComparison C) :
    Identity C :=
  hT.self_evaluable

theorem truth_eval_implies_non_contradiction
    (C : ComparisonOperator)
    (hT : TruthEvaluableComparison C) :
    NonContradiction C :=
  hT.reorder_single_valued

theorem truth_eval_implies_totality
    (C : ComparisonOperator)
    (hT : TruthEvaluableComparison C) :
    ExcludedMiddle C :=
  hT.determinate_continuous

theorem truth_eval_implies_composition
    (C : ComparisonOperator)
    (hT : TruthEvaluableComparison C) :
    FinitePairwisePolynomialClosure C :=
  hT.composite_determinate

theorem truth_eval_to_operative
    (C : ComparisonOperator)
    (hT : TruthEvaluableComparison C) :
    OperativePositiveRatioComparison C where
  identity := truth_eval_implies_identity C hT
  non_contradiction := truth_eval_implies_non_contradiction C hT
  continuous := truth_eval_implies_totality C hT
  scale_invariant := hT.scale_free
  non_trivial := hT.nontrivial

theorem reality_satisfies_logic
    (C : ComparisonOperator)
    (hT : TruthEvaluableComparison C) :
    SatisfiesLawsOfLogic C :=
  operative_to_laws_of_logic C
    (truth_eval_to_operative C hT)
    (truth_eval_implies_composition C hT)

theorem rcl_from_truth_evaluable_comparison
    (C : ComparisonOperator)
    (hT : TruthEvaluableComparison C) :
    ∃ (P : ℝ → ℝ → ℝ) (c : ℝ),
      DAlembert.Inevitability.HasMultiplicativeConsistency (derivedCost C) P ∧
      (∀ u v, P u v = 2 * u + 2 * v + c * u * v) :=
  rcl_polynomial_closure_theorem C
    (truth_eval_to_operative C hT)
    (truth_eval_implies_composition C hT)

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
