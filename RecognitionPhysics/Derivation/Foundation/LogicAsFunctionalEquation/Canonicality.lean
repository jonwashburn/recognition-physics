import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.DirectProof

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

structure MagnitudeOfMismatch (C : ComparisonOperator) : Prop where
  trivial_at_match : Identity C
  pair_symmetric : NonContradiction C
  determinate_continuous : ExcludedMiddle C
  scale_free : ScaleInvariant C
  nontrivial : NonTrivial C

theorem mismatch_to_operative
    (C : ComparisonOperator)
    (hM : MagnitudeOfMismatch C) :
    OperativePositiveRatioComparison C where
  identity := hM.trivial_at_match
  non_contradiction := hM.pair_symmetric
  continuous := hM.determinate_continuous
  scale_invariant := hM.scale_free
  non_trivial := hM.nontrivial

theorem canonical_identity
    (C : ComparisonOperator)
    (hM : MagnitudeOfMismatch C) :
    Identity C :=
  hM.trivial_at_match

theorem canonical_non_contradiction
    (C : ComparisonOperator)
    (hM : MagnitudeOfMismatch C) :
    NonContradiction C :=
  hM.pair_symmetric

theorem canonical_excluded_middle
    (C : ComparisonOperator)
    (hM : MagnitudeOfMismatch C) :
    ExcludedMiddle C :=
  hM.determinate_continuous

theorem canonical_scale_invariance
    (C : ComparisonOperator)
    (hM : MagnitudeOfMismatch C) :
    ScaleInvariant C :=
  hM.scale_free

theorem canonicality_of_encoding
    (C : ComparisonOperator)
    (hM : MagnitudeOfMismatch C)
    (hFinite : FinitePairwisePolynomialClosure C) :
    SatisfiesLawsOfLogic C :=
  operative_to_laws_of_logic C (mismatch_to_operative C hM) hFinite

theorem rcl_from_canonical_mismatch_encoding
    (C : ComparisonOperator)
    (hM : MagnitudeOfMismatch C)
    (hFinite : FinitePairwisePolynomialClosure C) :
    ∃ (P : ℝ → ℝ → ℝ) (c : ℝ),
      DAlembert.Inevitability.HasMultiplicativeConsistency (derivedCost C) P ∧
      (∀ u v, P u v = 2 * u + 2 * v + c * u * v) :=
  rcl_polynomial_closure_theorem C (mismatch_to_operative C hM) hFinite

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
