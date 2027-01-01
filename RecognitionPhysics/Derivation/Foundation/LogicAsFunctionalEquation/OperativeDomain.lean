import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.FiniteLogicalComparison

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

def OperativeDomainStructure (C : ComparisonOperator) : Prop :=
  FiniteLogicalComparison C

theorem operative_domain_satisfies_logic
    (C : ComparisonOperator)
    (hO : OperativeDomainStructure C) :
    SatisfiesLawsOfLogic C :=
  finite_logical_satisfies_laws C hO

theorem operative_domain_identification
    (C : ComparisonOperator)
    (hO : OperativeDomainStructure C) :
    RCLFamily (derivedCost C) :=
  finite_logical_comparison_forces_rcl C hO

theorem rcl_logic_reality_chain
    (C : ComparisonOperator)
    (hO : OperativeDomainStructure C) :
    SatisfiesLawsOfLogic C ∧ RCLFamily (derivedCost C) := by
  exact ⟨operative_domain_satisfies_logic C hO,
    operative_domain_identification C hO⟩

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
