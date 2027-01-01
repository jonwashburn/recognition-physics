import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.AnalyticCounterexample
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.RealityStructure

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

open RecognitionPhysics.Derivation.Foundation.DAlembert.Inevitability

def RCLFamily (F : ℝ → ℝ) : Prop :=
  ∃ (P : ℝ → ℝ → ℝ) (c : ℝ),
    HasMultiplicativeConsistency F P ∧
    (∀ u v, P u v = 2 * u + 2 * v + c * u * v)

def CountedOnceCombiner (P : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, ∀ u v, P u v = a + b * u + c * v + d * u * v

def SymmetricCombiner (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v, P u v = P v u

def CountedOnceComposition (C : ComparisonOperator) : Prop :=
  ∃ P : ℝ → ℝ → ℝ,
    CountedOnceCombiner P ∧
    SymmetricCombiner P ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      derivedCost C (x * y) + derivedCost C (x / y) =
        P (derivedCost C x) (derivedCost C y))

theorem counted_once_to_finite_pairwise_polynomial
    (C : ComparisonOperator)
    (hCount : CountedOnceComposition C) :
    FinitePairwisePolynomialClosure C := by
  rcases hCount with ⟨P, ⟨a, b, c, d, hP⟩, hSym, hCons⟩
  refine ⟨P, ?_, hSym, hCons⟩
  refine ⟨a, b, c, d, 0, 0, ?_⟩
  intro u v
  rw [hP]
  ring

theorem counted_once_combiner_forces_rcl
    (C : ComparisonOperator)
    (hOp : OperativePositiveRatioComparison C)
    (hCount : CountedOnceComposition C) :
    RCLFamily (derivedCost C) := by
  rcases hCount with ⟨P, ⟨a, b, c, d, hP⟩, hSym, hCons⟩
  rcases rcl_direct_theorem C hOp P a b c d hP hSym hCons with
    ⟨c0, hRCL⟩
  exact ⟨P, c0, hCons, hRCL⟩

theorem double_counting_not_allowed :
    ¬ ∃ c : ℝ, ∀ a b : ℝ, 0 < a → 0 < b →
      quarticCombiner a b = 2 * a + 2 * b + c * a * b :=
  quarticCombiner_not_rcl_family

theorem analytic_reparameterization_not_counted_once :
    ¬ ∃ c : ℝ, ∀ s : ℝ, reparamDiagonal s = degreeTwoDiagonal c s :=
  reparam_diagonal_not_degree_two

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
